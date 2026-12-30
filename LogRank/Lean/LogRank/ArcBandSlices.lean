module

public import LogRank.ArcBandFilter
public import LogRank.ArcBandFlag

/-! Successive orthogonal spectral bands, including the terminal complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression Sobolev
open scoped Classical
variable {Z : Type} [Fintype Z] {d N j m : ℕ}

def bands (v : Coef Z d) (N : ℕ) : Flag (Key Z d) where
  atLevel := fun n => Nat.casesOn n 0 (G v N)
  ortho := by
    rintro (_|j)
    · exact ⟨transpose_zero,Matrix.zero_mul _⟩
    exact G_ortho v N j
  nested := by
    rintro (_|j) m h
    · exact Matrix.mul_zero _
    cases m with
    | zero => omega
    | succ m => exact G_nested v N (Nat.le_of_succ_le_succ h)
  start := rfl

def J (v : Coef Z d) (N j : ℕ) := (bands v N).span j (j+1)

theorem J_zero (v : Coef Z d) (N : ℕ) : J v N 0 = G v N 0 := sub_zero _

theorem J_succ (v : Coef Z d) (N j : ℕ) :
    J v N (j+1) = G v N (j+1) - G v N j := rfl

theorem J_ortho (v : Coef Z d) (N j : ℕ) : PairBand.Ortho (J v N j) :=
  (bands v N).ortho_span (Nat.le_succ _)

theorem J_symm (v : Coef Z d) (N j : ℕ) : (J v N j)ᵀ = J v N j :=
  (J_ortho v N j).symm

theorem J_sq (v : Coef Z d) (N j : ℕ) : J v N j * J v N j = J v N j :=
  (J_ortho v N j).sq

theorem J_short (v : Coef Z d) (N j : ℕ) : Moment.Contractive (J v N j) :=
  (J_ortho v N j).short

theorem G_J (v : Coef Z d) (N : ℕ) (h : j ≤ m) : G v N m * J v N j = J v N j :=
  (bands v N).above (j := m+1) (a := j) (b := j+1) (by omega) (by omega)

theorem J_G (v : Coef Z d) (N : ℕ) (h : j ≤ m) : J v N j * G v N m = J v N j :=
  (bands v N).above' (j := m+1) (a := j) (b := j+1) (by omega) (by omega)

theorem G_J_zero (v : Coef Z d) (N : ℕ) (h : m < j) : G v N m * J v N j = 0 :=
  (bands v N).below (j := m+1) (a := j) (b := j+1) (by omega) (by omega)

theorem J_G_zero (v : Coef Z d) (N : ℕ) (h : m < j) : J v N j * G v N m = 0 :=
  (bands v N).below' (j := m+1) (a := j) (b := j+1) (by omega) (by omega)

theorem J_sum (v : Coef Z d) (N j : ℕ) :
    ∑ i ∈ Finset.range (j+1), J v N i = G v N j := by
  unfold J Flag.span
  rw [sum_range_sub,(bands v N).start,sub_zero]
  rfl

theorem J_J_zero (v : Coef Z d) (N : ℕ) (h : j ≠ m) : J v N j * J v N m = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [← J_G v N (le_refl j),Matrix.mul_assoc,G_J_zero v N h,Matrix.mul_zero]
  rw [← G_J v N (le_refl m),← Matrix.mul_assoc,J_G_zero v N h,Matrix.zero_mul]

end LogRank.Square.Fast.Arc
