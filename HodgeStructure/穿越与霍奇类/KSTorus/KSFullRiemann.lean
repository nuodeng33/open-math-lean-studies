import KSFullIsogeny

namespace KSTorus
open KSClifford KSEnergy Finset
open scoped Matrix Manifold ContDiff
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

def lattice (a : N → ℤ) := fun i => (a i:ℝ)

omit [Fintype N] [DecidableEq N] in
theorem kernelProj (x : N → ℝ) : proj x = 0 ↔ ∃ a : N → ℤ, lattice a = x := by
  constructor
  · intro e
    have h (i : N) : ∃ n : ℤ, (n:ℝ) = x i := by
      have k : (x i : Circle) = 0 := congrFun e i
      obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp k
      exact ⟨n,by simpa using hn⟩
    choose a ha using h
    exact ⟨a,funext ha⟩
  rintro ⟨a,rfl⟩
  funext i
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨a i,by simp [lattice]⟩

theorem integralValue (Z : Mat ℤ N) (u v : N → ℤ) :
    read₂ (R (Q Z)) (lattice u) (lattice v) = ((u ⬝ᵥ (Z *ᵥ v):ℤ):ℝ) := by
  simp [read₂,lattice,dotProduct,Matrix.mulVec,rentry,qentry]

theorem positiveMul {J P : Mat ℝ N} (h : Polar J P) {a : ℝ} (ha : 0 < a) : Polar J (a • P) := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.transpose_smul,h.1,smul_neg]
  · rw [mul_smul_comm,smul_mul_assoc,←smul_add,h.2.1,smul_zero]
  rw [smul_mul_assoc]
  have g : metricPositive (P * Jᵀ) := by
    intro x hx
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp h.2.2).2 hx
  have y : (P*Jᵀ)ᵀ = P*Jᵀ := by simpa using h.2.2.isHermitian.eq
  apply metricPosDef _ (by rw [Matrix.transpose_smul,y])
  intro x hx
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_pos ha (g x hx)

theorem complexCompatible {J P : Mat ℝ N} (h : Polar J P) (j : J*J = -1) (u v : N → ℝ) :
    read₂ P (Jᵀ *ᵥ u) (Jᵀ *ᵥ v) = read₂ P u v := by
  rw [evaluate₂,eq_neg_of_add_eq_zero_left h.2.1,neg_mul,Matrix.mul_assoc,
    ←Matrix.transpose_mul,j,Matrix.transpose_neg,Matrix.transpose_one,mul_neg,mul_one,neg_neg]

namespace Mark
variable (P : Mark N)

def form (Z : Mat ℤ N) (v w : P.Space) :=
  read₂ (R (Q Z)) (P.home.symm v) (P.home.symm w)

def Riemann (Z : Mat ℤ N) :=
  Polar P.J (R (Q Z)) ∧
  (∀ v w, P.exp v = 0 → P.exp w = 0 → ∃ n : ℤ, P.form Z v w = n) ∧
  (∀ v w, P.form Z v w = -P.form Z w v) ∧
  (∀ v w, P.form Z (Complex.I • v) (Complex.I • w) = P.form Z v w) ∧
  (∀ v, v ≠ 0 → 0 < P.form Z v (Complex.I • v))

theorem imaginary (v : P.Space) : P.home.symm (Complex.I • v) = P.Jᵀ *ᵥ P.home.symm v := by
  rw [P.inverseScale,act,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_add,tangent]

theorem integralRiemann {Z : Mat ℤ N} (h : Polar P.J (R (Q Z))) : P.Riemann Z := by
  refine ⟨h,?_,?_,?_,?_⟩
  · intro v w hv hw
    obtain ⟨a,ha⟩ := (kernelProj (P.home.symm v)).mp hv
    obtain ⟨b,hb⟩ := (kernelProj (P.home.symm w)).mp hw
    exact ⟨_,by rw [form,←ha,←hb,integralValue]⟩
  · intro v w
    rw [form,form,read₂,read₂,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
      h.1,Matrix.neg_mulVec,neg_dotProduct,dotProduct_comm]
  · intro v w
    rw [form,form,P.imaginary,P.imaginary]
    exact complexCompatible h P.complex _ _
  intro v hv
  have hn : P.home.symm v ≠ 0 := by
    intro e
    exact hv (P.home.symm.injective (e.trans (show P.home.symm 0 = 0 from map_zero P.realModel.symm).symm))
  rw [form,P.imaginary,read₂,Matrix.mulVec_mulVec]
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp h.2.2).2 hn

theorem rationalRiemann {A : Mat ℚ N} (h : Polar P.J (R A)) :
    ∃ r : ℕ, 0 < r ∧ ∃ Z, Q Z = (r:ℚ) • A ∧ P.Riemann Z := by
  obtain ⟨r,hr,Z,hz⟩ := integralClear A
  refine ⟨r,hr,Z,hz,P.integralRiemann ?_⟩
  rw [liftClear hz]
  exact positiveMul h (by exact_mod_cast hr)

end Mark
end
end KSTorus
