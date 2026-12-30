import KSFullPolarized

namespace KSEnergy
open KSClifford
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N] {G H J K P : Mat ℝ N}

theorem pullPolar (h : Polar K P) (i : G*H=1) (j : H*G=1) (e : G*J=K*G) :
    Polar J (H*P*Hᵀ) := by
  have w : J * H = H * K := by
    calc
      _ = H * (G * J) * H := by rw [←Matrix.mul_assoc,j,one_mul]
      _ = _ := by rw [e,Matrix.mul_assoc,Matrix.mul_assoc,i,mul_one]
  have t : Hᵀ * Jᵀ = Kᵀ * Hᵀ := by rw [←Matrix.transpose_mul,w,Matrix.transpose_mul]
  have d : (H * P * Hᵀ) * Jᵀ = H * (P * Kᵀ) * Hᵀ := by
    simp only [Matrix.mul_assoc,t]
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,h.1,
      neg_mul,mul_neg,Matrix.mul_assoc]
  · rw [d,← Matrix.mul_assoc,← Matrix.mul_assoc,w,Matrix.mul_assoc H K P,←add_mul,←mul_add,
      h.2.1,mul_zero,zero_mul]
  rw [d]
  have g : metricPositive (P * Kᵀ) := by
    intro x hx
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp h.2.2).2 hx
  apply metricPosDef
  · intro x hx
    have nz : Hᵀ *ᵥ x ≠ 0 := by
      intro z
      have r := congrArg (Gᵀ *ᵥ ·) z
      rw [Matrix.mulVec_mulVec,←Matrix.transpose_mul,j,Matrix.transpose_one,
        Matrix.one_mulVec,Matrix.mulVec_zero] at r
      exact hx r
    have a := congruence Hᵀ (P*Kᵀ) x
    rw [Matrix.transpose_transpose] at a
    rw [a]
    exact g _ nz
  have y : (P*Kᵀ)ᵀ = P*Kᵀ := by simpa using h.2.2.isHermitian.eq
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,y]
  simp only [Matrix.mul_assoc]

end
end KSEnergy

namespace KSFull
open KSClifford KSClifford.System KSEnergy
open scoped Matrix
noncomputable section

theorem raisedPlane (a : VQ) :
    (fibre ℝ).plane (liftDir a) = base ℝ (actual.plane a) := by
  rw [KSClifford.System.plane,liftMatrix,KSClifford.System.plane,map_mul]
  rfl

theorem reachedPositive {d : ℚ} (hd : 0 < d) {x y a : VR} {n : VQ}
    (h : polarizedAt d n x y) (f : (fibre ℝ).frame x y a) (v : (fibre ℝ).valid x y a) :
    ∃ T : QMat, (T = actual.plane n ∨ T = -actual.plane n) ∧
      Polar ((fibre ℝ).rotation x y) (base ℝ T) := by
  have r : 0 < (fibre ℝ).dot (liftDir n) (liftDir n) := by
    rw [liftDot,h.2.1]
    exact_mod_cast hd
  have e := (fibre ℝ).eitherSign f v h.2.2.1 h.2.2.2 r
  rw [raisedPlane] at e
  rcases e with t|t
  · exact ⟨_,Or.inl rfl,t⟩
  exact ⟨-actual.plane n,Or.inr rfl,by rw [map_neg]; exact t⟩

theorem pulledPositive {J K : M ℝ} {Q P : QMat} (h : IsUnit Q)
    (e : base ℝ Q * J = K * base ℝ Q) (p : Polar K (base ℝ P)) :
    ∃ T : QMat, Polar J (base ℝ T) ∧ Q * T * Qᵀ = P := by
  obtain ⟨A,rfl⟩ := h
  let B := (A⁻¹ : QMatˣ).val
  have i : (A : QMat) * B = 1 := Units.mul_inv A
  have j : B * (A : QMat) = 1 := Units.inv_mul A
  refine ⟨B*P*Bᵀ,?_,?_⟩
  · rw [map_mul,map_mul,change_transpose]
    exact pullPolar p (by rw [←map_mul,i,map_one]) (by rw [←map_mul,j,map_one]) e
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,i,one_mul,Matrix.mul_assoc,
    ←Matrix.transpose_mul,i,Matrix.transpose_one,mul_one]

end
end KSFull
