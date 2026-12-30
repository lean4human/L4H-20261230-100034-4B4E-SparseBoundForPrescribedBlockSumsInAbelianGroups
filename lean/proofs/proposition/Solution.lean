import Mathlib
import Target
import LevProof.Block

theorem Lev.card_filter_le {α : Type} (s : Finset α) (p q : α → Prop)
    (ip : DecidablePred p) (iq : DecidablePred q) (h : ∀ a, p a → q a) :
    (@Finset.filter α p ip s).card ≤ (@Finset.filter α q iq s).card := by
  refine Finset.card_le_card ?_
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.2⟩

theorem Lev.card_le_mul (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℕ)
    (B : Fin (Fintype.card G) → Fin (r + 1)) (R : Fin (r + 1))
    (hmax : ∀ i, levBlockSize B i ≤ levBlockSize B R) :
    Fintype.card G ≤ (r + 1) * levBlockSize B R := by
  have h1 : (Finset.univ : Finset (Fin (Fintype.card G))).card =
      ∑ i : Fin (r + 1), levBlockSize B i := by
    unfold levBlockSize
    exact Finset.card_eq_sum_card_fiberwise (f := B) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have h2 : ∑ i : Fin (r + 1), levBlockSize B i ≤ ∑ _i : Fin (r + 1), levBlockSize B R :=
    Finset.sum_le_sum (fun i _ => hmax i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

theorem Lev.count_bound (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℕ)
    (B : Fin (Fintype.card G) → Fin (r + 1)) (R : Fin (r + 1)) (u : Fin (r + 1) → G)
    (hpos : ∀ i, 0 < levBlockSize B i) :
    ((Finset.univ : Finset (Fin (Fintype.card G) ≃ G)).filter fun σ =>
      ∀ i : Fin (r + 1), i ≠ R →
        (∑ j : Fin (Fintype.card G), if B j = i then σ j else 0) = u i).card *
      (levBlockSize B R + 1) ^ r ≤ Nat.factorial (Fintype.card G) := by
  have key := LevProof.block_peel_bound (P := Fin (Fintype.card G)) (G := G)
    (fun i : Fin (r + 1) => Finset.univ.filter fun j => B j = i)
    (Finset.univ.filter fun j => B j = R) u (Finset.univ.erase R)
    (by
      intro i _
      exact Finset.card_pos.mp (hpos i))
    (by
      intro i hi
      have hne : i ≠ R := Finset.ne_of_mem_erase hi
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact hne ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2))
    (by
      intro i _ k _ hik
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact hik ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2))
  have hI : (Finset.univ.erase R : Finset (Fin (r + 1))).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ R), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard : Fintype.card (Fin (Fintype.card G) ≃ G) = Nat.factorial (Fintype.card G) := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm, Fintype.card_fin]
  rw [hI, hcard] at key
  refine le_trans (Nat.mul_le_mul_right _ (Lev.card_filter_le _ _ _ _ _ ?_)) key
  intro σ hσ i hi
  have h := hσ i (Finset.ne_of_mem_erase hi)
  rw [Finset.sum_filter]
  exact h

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ _ r B R u hpos hmax
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have hnR : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hn
  have hb : (0 : ℝ) < (levBlockSize B R : ℝ) + 1 := by positivity
  have hfact : (0 : ℝ) < (Nat.factorial (Fintype.card G) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  constructor
  · unfold levBlockProb
    rw [div_le_div_iff₀ hfact (by positivity), one_mul]
    have h := Lev.count_bound G r B R u hpos
    exact_mod_cast h
  · have hle := Lev.card_le_mul G r B R hmax
    have hle' : (Fintype.card G : ℝ) ≤ ((r : ℝ) + 1) * ((levBlockSize B R : ℝ) + 1) := by
      have : Fintype.card G ≤ (r + 1) * (levBlockSize B R + 1) := by nlinarith
      exact_mod_cast this
    have hbase : 1 / ((levBlockSize B R : ℝ) + 1) ≤ ((r : ℝ) + 1) / (Fintype.card G : ℝ) := by
      rw [div_le_div_iff₀ hb hnR]
      linarith
    calc 1 / ((levBlockSize B R : ℝ) + 1) ^ r = (1 / ((levBlockSize B R : ℝ) + 1)) ^ r := by
          rw [div_pow, one_pow]
      _ ≤ (((r : ℝ) + 1) / (Fintype.card G : ℝ)) ^ r :=
          pow_le_pow_left₀ (by positivity) hbase r
