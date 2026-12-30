import KSFinalRationalSwitch

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

variable {r : ℕ} {Z : Subalgebra K A} {L : A →ₗ[K] K}


/-- A trace-dual pair in a given rational subalgebra, with no splitting field. -/
structure TraceFrame (Z : Subalgebra K A) (L : A →ₗ[K] K) (r : ℕ) where
  b : Fin r → A
  w : Fin r → A
  hb : ∀ i, b i ∈ Z
  hw : ∀ i, w i ∈ Z
  diag : ∀ i, L (b i * w i) = 1
  left : ∀ z ∈ Z, (∑ i, L (w i * z) • b i) = z
  right : ∀ z ∈ Z, (∑ i, L (b i * z) • w i) = z

namespace TraceFrame
variable (B : TraceFrame Z L r)

def swap (hl : ∀ x y, L (x*y) = L (y*x)) : TraceFrame Z L r where
  b := B.w
  w := B.b
  hb := B.hw
  hw := B.hb
  left := B.right
  right := B.left
  diag i := (hl _ _).trans (B.diag i)

def raw : Module.End K A where
  toFun x := ∑ i, B.b i * x * B.w i
  map_add' x y := by simp only [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [mul_smul_comm,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

theorem raw_val (x : A) : B.raw x = ∑ i, B.b i * x * B.w i := rfl

theorem raw_mem (x : A) (hx : x ∈ Z) : B.raw x ∈ Z := by
  rw [raw_val]
  exact Z.sum_mem fun i _ => Z.mul_mem (Z.mul_mem (B.hb i) hx) (B.hw i)

theorem raw_left (x y : A) (hx : ∀ z ∈ Z, z*x = x*z) :
    B.raw (x*y) = x*B.raw y := by
  rw [raw_val,raw_val,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc (B.b i),hx _ (B.hb i)]
  simp only [mul_assoc]

variable (hl : ∀ x y, L (x*y)=L (y*x))
include hl

/-- The trace-dual Casimir has image in the centralizer of Z. -/
theorem raw_commutes (x z : A) (hz : z ∈ Z) : z*B.raw x = B.raw x*z := by
  rw [raw_val,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, (L (B.w j * (z * B.b i))) • (B.b j * x * B.w i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← smul_mul_assoc,← Finset.sum_mul,
        B.left _ (Z.mul_mem hz (B.hb i)),mul_assoc]
    _ = ∑ j, ∑ i, L (B.b i * (B.w j * z)) • (B.b j * x * B.w i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,hl (B.w j * z)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [← mul_smul_comm,← Finset.mul_sum,
        B.right _ (Z.mul_mem (B.hw j) hz),mul_assoc]

theorem raw_trace (x : A) : L (B.raw x) = L ((B.swap hl).raw 1 * x) := by
  rw [raw_val,raw_val,Finset.sum_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L (B.b i * x * B.w i) = L (B.w i * 1 * B.b i * x)
  rw [hl (B.b i * x),mul_one,mul_assoc]

end TraceFrame

end
end KSFinal
