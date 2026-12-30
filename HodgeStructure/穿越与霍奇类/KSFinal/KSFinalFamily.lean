import KSFinalBands

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]


/-- A finite orthogonal Clifford family inside an arbitrary associative algebra. -/
structure Family (K I A : Type*) [Field K] [Ring A] [Algebra K A] where
  E : I → A
  ν : I → K
  nz : ∀ i, ν i ≠ 0
  sq : ∀ i, E i * E i = (ν i) • (1 : A)
  anti : ∀ i j, i ≠ j → E i * E j = -(E j * E i)

namespace Family
variable (F : Family K I A)

def unit (i : I) : Aˣ where
  val := F.E i
  inv := (F.ν i)⁻¹ • F.E i
  val_inv := by rw [mul_smul_comm,F.sq,inv_smul_smul₀ (F.nz i)]
  inv_val := by rw [smul_mul_assoc,F.sq,inv_smul_smul₀ (F.nz i)]

theorem isUnit (i : I) : IsUnit (F.E i) := (F.unit i).isUnit

def τ (i : I) : Module.End K A :=
  (LinearMap.mulLeft K (F.E i)).comp (LinearMap.mulRight K ((F.unit i)⁻¹).val)

theorem shift (i : I) (x : A) : F.τ i x * F.E i = F.E i * x := by
  change (F.unit i).val * (x * ((F.unit i)⁻¹).val) * (F.unit i).val = _
  rw [mul_assoc, mul_assoc,Units.inv_mul, mul_one]
  rfl

theorem τ_mul (i : I) (x y : A) : F.τ i (x*y) = F.τ i x * F.τ i y := by
  apply (F.isUnit i).mul_right_cancel
  rw [F.shift, mul_assoc,F.shift,← mul_assoc (F.τ i x),F.shift,mul_assoc]

theorem τ_one (i : I) : F.τ i 1 = 1 := by
  apply (F.isUnit i).mul_right_cancel
  rw [F.shift, mul_one, one_mul]

theorem τ_involution (i : I) (x : A) : F.τ i (F.τ i x) = x := by
  apply (F.isUnit i).mul_right_cancel
  apply (F.isUnit i).mul_right_cancel
  rw [F.shift,mul_assoc,F.shift,← mul_assoc,F.sq,smul_mul_assoc,one_mul,
      mul_assoc,F.sq,mul_smul_comm,mul_one]

theorem τ_commute (i j : I) (x : A) : F.τ i (F.τ j x) = F.τ j (F.τ i x) := by
  by_cases hij : i = j
  · rw [hij]
  apply ((F.isUnit i).mul (F.isUnit j)).mul_right_cancel
  calc
    _ = F.E i * F.E j * x := by rw [← mul_assoc,F.shift,mul_assoc,F.shift,mul_assoc]
    _ = -(F.E j * F.E i * x) := by rw [F.anti i j hij,neg_mul]
    _ = _ := by
      rw [F.anti i j hij,mul_neg,← mul_assoc (F.τ j _),F.shift,mul_assoc (F.E j) (F.τ i x),F.shift,
          mul_assoc]

theorem τ_fixed (i : I) (x : A) : F.τ i x = x ↔ F.E i * x = x * F.E i := by
  rw [← F.shift]
  exact ⟨fun h => by rw [h],(F.isUnit i).mul_right_cancel⟩

theorem τ_letter [DecidableEq I] (i j : I) :
    F.τ i (F.E j) = if i = j then F.E j else -F.E j := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (F.τ_fixed i (F.E i)).mpr rfl
  · rw [ite_eq_right h]
    apply (F.isUnit i).mul_right_cancel
    rw [F.shift, F.anti i j h, neg_mul]

end Family
end
end KSFinal
