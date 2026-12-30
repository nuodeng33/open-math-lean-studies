import KSFullRatPieces

namespace KSGram
open KSFull KSClifford KSTorus Finset
open scoped Matrix
noncomputable section

def integral (X : M ℝ) := ∃ W : KSFull.Mat, X = overR W

def homogeneous (p : M ℝ → Prop) := ∀ X, p X → ∀ r : ℝ, p (r • X)

theorem integral.rational {X : M ℝ} (h : integral X) : QMatrix X := by
  obtain ⟨W,rfl⟩ := h
  exact ⟨KSFull.rational W,rfl⟩

theorem QLine.actual {X : M ℝ} (h : QLine X) :
    ∃ s : ℝ, Radial s ∧ integral (s • X) := by
  obtain ⟨x,h,Y,e⟩ := h
  obtain ⟨r,hr,Z,f⟩ := integralClear Y
  refine ⟨r*x,Radial.mul ?_ h,Z,?_⟩
  · exact ⟨by positivity,QCoeff.pow ⟨r,by norm_num⟩ 2⟩
  rw [mul_smul,e]
  change _ = base ℝ (Q Z)
  rw [f,change_smul]
  simp

variable {p : M ℝ → Prop}

theorem rescale {X : M ℝ} (h : QLine X) (hp : homogeneous p) (t : p X) :
    ∃ Y r, p Y ∧ integral Y ∧ (0:ℚ) < r ∧ sq4 X = (r:ℝ) • sq4 Y := by
  obtain ⟨s,⟨nz,v,d⟩,e⟩ := h.actual
  have a : 0 < v := by
    have w : 0 < (v:ℝ) := by rw [←d]; exact sq_pos_of_ne_zero nz
    exact_mod_cast w
  exact ⟨s • X,v⁻¹,hp X t s,e,inv_pos.mpr a,by
    rw [qScale,Rat.cast_inv,←d,inv_smul_smul₀ (pow_ne_zero _ nz)]⟩

theorem tensorIntegral {X : M ℝ} (h : integral X) (a b : C → ℤ) :
    ∃ n : ℤ, read₂ X (lattice a) (lattice b) = (n:ℝ) := by
  obtain ⟨W,rfl⟩ := h
  refine ⟨a ⬝ᵥ (W *ᵥ b),?_⟩
  have f (i j : C) : overR W i j = (W i j:ℝ) := by
    change ((W i j:ℚ):ℝ) = _
    simp
  simp [read₂,dotProduct,Matrix.mulVec,lattice,f]

theorem over.scaleClosed (U : Submodule ℝ V6) : homogeneous (over U) := by
  intro X h r
  refine ⟨by rw [Matrix.transpose_smul,h.1,smul_neg],?_⟩
  intro x y a b c
  rw [System.D₂,mul_smul_comm,smul_mul_assoc,←smul_add]
  exact (congrArg (fun Y : M ℝ => r • Y) (h.2 x y a b c)).trans (smul_zero _)

theorem fixed.scaleClosed (U : Submodule ℝ V6) : homogeneous (fixed U) := by
  intro X h r
  refine ⟨by rw [Matrix.transpose_smul,h.1,smul_neg],?_⟩
  intro x y i j a b c
  rw [System.D₂,mul_smul_comm,smul_mul_assoc,←smul_add]
  exact (congrArg (fun Y : M ℝ => r • Y) (h.2 x y i j a b c)).trans (smul_zero _)

end
end KSGram
