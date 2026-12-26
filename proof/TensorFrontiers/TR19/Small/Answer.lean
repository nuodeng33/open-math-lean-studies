module

public import TensorFrontiers.TR19.Small.Sieve
public import TensorFrontiers.TR19.Small.HopfLoss
public import TensorFrontiers.TR19.Small.PairLoss
public import TensorFrontiers.TR19.Small.Octonion

/-! The exact norm ratio for every ordered real three-way format of side length at most eight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.TR19.Pencil

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

private theorem five {A : Table 5 5 c} (h : Feasible A) (hd : Diagonal A)
    (hc : c = 5 ∨ c = 6) : mass A ≤ (score 5 5 c : ℝ) := by
  have he : mass A = matSq (A 0) + (matSq (A 1) + (matSq (A 2) + (matSq (A 3) + (matSq (A 4))))) := by
    simp only [mass, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  have hp := pair_loss_five h hd 0 4 (by decide)
  rcases hc with rfl | rfl
  · have h1 := hopf_loss h hd 1 (by decide) (by decide) (by decide)
    have h2 := (hd.sorted (show (1 : Fin 5) ≤ 2 by decide)).trans h1
    have h3 := (hd.sorted (show (1 : Fin 5) ≤ 3 by decide)).trans h1
    rw [show score 5 5 5 = 19 by decide +kernel]
    norm_num at hp h1 h2 h3 ⊢
    linarith only [he, hp, h1, h2, h3]
  have h1 := axis_cap h 1
  have h2 := hopf_loss h hd 2 (by decide) (by decide) (by decide)
  have h3 := (hd.sorted (show (2 : Fin 5) ≤ 3 by decide)).trans h2
  rw [show score 5 5 6 = 21 by decide +kernel]
  norm_num at hp h1 h2 h3 ⊢
  linarith only [he, hp, h1, h2, h3]

private theorem six3 {A : Table 3 6 6} (h : Feasible A) (hd : Diagonal A) :
    mass A ≤ (score 3 6 6 : ℝ) := by
  have he : mass A = matSq (A 0) + (matSq (A 1) + (matSq (A 2))) := by
    simp only [mass, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  have h02 := pair_loss_even h hd (by decide) 0 2 (by decide)
  have h1 := axis_cap h 1
  rw [show score 3 6 6 = 16 by decide +kernel]
  norm_num at h02 h1 ⊢
  linarith only [he, h02, h1]

private theorem six4 {A : Table 4 6 6} (h : Feasible A) (hd : Diagonal A) :
    mass A ≤ (score 4 6 6 : ℝ) := by
  have he : mass A = matSq (A 0) + (matSq (A 1) + (matSq (A 2) + (matSq (A 3)))) := by
    simp only [mass, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  have h02 := pair_loss_even h hd (by decide) 0 2 (by decide)
  have h13 := pair_loss_even h hd (by decide) 1 3 (by decide)
  rw [show score 4 6 6 = 20 by decide +kernel]
  norm_num at h02 h13 ⊢
  linarith only [he, h02, h13]

private theorem six5 {A : Table 5 6 6} (h : Feasible A) (hd : Diagonal A) :
    mass A ≤ (score 5 6 6 : ℝ) := by
  have he : mass A = matSq (A 0) + (matSq (A 1) + (matSq (A 2) + (matSq (A 3) + (matSq (A 4))))) := by
    simp only [mass, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  have h02 := pair_loss_even h hd (by decide) 0 2 (by decide)
  have h13 := pair_loss_even h hd (by decide) 1 3 (by decide)
  have h4 := double_loss h hd 4 (by decide)
  rw [show score 5 6 6 = 24 by decide +kernel]
  norm_num at h02 h13 h4 ⊢
  linarith only [he, h02, h13, h4]

private theorem six6 {A : Table 6 6 6} (h : Feasible A) (hd : Diagonal A) :
    mass A ≤ (score 6 6 6 : ℝ) := by
  have he : mass A = matSq (A 0) + (matSq (A 1) + (matSq (A 2) + (matSq (A 3) + (matSq (A 4) + (matSq (A 5)))))) := by
    simp only [mass, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  have h02 := pair_loss_even h hd (by decide) 0 2 (by decide)
  have h13 := pair_loss_even h hd (by decide) 1 3 (by decide)
  have h4 := double_loss h hd 4 (by decide)
  have h5 := (hd.sorted (show (4 : Fin 6) ≤ 5 by decide)).trans h4
  rw [show score 6 6 6 = 28 by decide +kernel]
  norm_num at h02 h13 h4 h5 ⊢
  linarith only [he, h02, h13, h4, h5]

theorem upper (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 8)
    (A : Table a b c) (h : Feasible A) : mass A ≤ (score a b c : ℝ) := by
  obtain ⟨B,hB,he,hd⟩ := diagonalize h
  rw [← he]
  have hh := (classify ha hab hbc hc).1
  rcases hh with h₀ | ⟨j,hj,hodd,hsize⟩ | ⟨rfl,rfl,hf⟩ | ⟨rfl,rfl,hl,hu⟩
  · exact (basic_cap hB).trans (by exact_mod_cast h₀)
  · have hg := hopf_loss hB hd j (by omega) hj ((Nat.odd_iff).mpr hodd)
    apply (tail_cap hB hd j hg).trans
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  · exact five hB hd hf
  interval_cases a
  · exact six3 hB hd
  · exact six4 hB hd
  · exact six5 hB hd
  exact six6 hB hd

/-- An exact finite formula, with an octonion extremizer in every case. -/
theorem exact_three (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 8) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by
  have hs := (classify ha hab hbc hc).2
  exact exact_of_bound (by omega) (by omega) (by omega) (by exact_mod_cast hs)
    (upper ha hab hbc hc) (octonion (by omega) (by omega) hc)

end TensorFrontiers.TR19.Small
