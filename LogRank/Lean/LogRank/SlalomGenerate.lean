module

public import LogRank.SlalomAsymmetric

/-! An exact linear representation can replace either rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

/-- Any preconditioned dictionary is allowed, with no bound on its number of columns. -/
theorem generated {X I : Type} [Fintype I] [Fintype X] {v : X → H → ℝ}
    {M : Matrix H I ℝ} {x : X → I → ℝ} {s : ℝ} {l : ℕ}
    (hs : 0 < s) (he : ∀ i, M *ᵥ x i = v i) (hx : ∀ i, en (x i) ≤ s)
    (hc : 2 * Angle.mass M * s ≤ (b:ℝ)^E)
    (hl : 1 ≤ l) (p : ℕ) :
    Sketch (power v l p) ((b:ℝ)^(E*(l*p))) (1/2^p) := by
  have hm := matrixPower_mass M (l*p)
  have hh (i : X) : matrixPower M (l*p) *ᵥ mono (x i) (l*p) = power v l p i := by
    rw [matrixPower_apply, he]
    rfl
  have hu (i : X) : en (mono (x i) (l*p)) ≤ s^(l*p) := by
    rw [en_mono]
    exact pow_le_pow_left₀ (en_nn _) (hx i) _
  have hi := generated_sketch _ _ _ hm.le hu
    (by positivity : 0 < ((2*s)^(l*p))⁻¹) hh
  apply grow hi
  · rw [div_inv_eq_mul, ← mul_pow, pow_mul (b:ℝ) E]
    exact pow_le_pow_left₀ (mul_nonneg (Angle.mass_nn M) (by positivity))
      (by rwa [← mul_assoc, mul_comm (Angle.mass M) 2]) _
  rw [show ((2*s)^(l*p))⁻¹ * s^(l*p) = 1/2^(l*p) by rw [mul_pow]; field_simp]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hl))

theorem generated_right (C : Lens.Left.Witness Q d t V)
    (ht : 0 < t)
    (hm : 2 * Angle.mass Q * ((t^d:ℕ):ℝ)^2 ≤ (b:ℝ)^F) (p : ℕ) :
    Sketch (power C.w (MatchScale.length d) p)
      ((b:ℝ)^(F*(MatchScale.length d*p))) (1/2^p) := by
  refine generated (M := rightShape Q) (x := fun i => pair (C.v i) (C.c i))
    (by positivity : 0 < ((t^d:ℕ):ℝ)^2) ?_ ?_ ?_ (MatchScale.long d) p
  · intro i
    rw [rightShape_read (C.lift i), C.apply_right]
  · intro i
    rw [en_pair, show en (C.v i) = 1 from C.left i, one_mul]
    exact C.budget i
  rwa [rightShape_mass]

end LogRank.Slalom
