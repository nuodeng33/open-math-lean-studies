import ShortSplit

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Matrix ι ι ℤ} {C : Matrix κ ι ℤ} {D : Matrix ι κ ℤ}

def toR {I J : Type*} (X : Matrix I J ℤ) : Matrix I J ℝ := X.map (Int.castRingHom ℝ)

theorem toR_prod {I J K : Type*} [Fintype J] (U : Matrix I J ℤ) (V : Matrix J K ℤ) :
    toR (U * V) = toR U * toR V := Matrix.map_mul

theorem toR_transpose {I J : Type*} (U : Matrix I J ℤ) :
    toR Uᵀ = (toR U)ᵀ := rfl

theorem toR_det (U : Matrix κ κ ℤ) : (toR U).det = (U.det : ℝ) :=
  (Int.cast_det U).symm

omit [DecidableEq ι]
omit [Fintype ι] in
theorem int_symm (hp : (toR Q).PosSemidef) : Q.IsSymm := by
  have h := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial] at h
  apply Matrix.ext
  intro i j
  exact Int.cast_injective (α := ℝ)
    (show (Qᵀ i j : ℝ) = (Q i j : ℝ) from congrArg (fun M => M i j) h)

theorem lift_section (h : Split Q C D) (hp : (toR Q).PosSemidef) :
    toR C * toR D = 1 ∧
    (toR (Dᵀ * Q * D)).PosSemidef ∧ 1 ≤ (toR (Dᵀ * Q * D)).det ∧
    (toR C)ᵀ * toR (Dᵀ * Q * D) * toR C = toR Q := by
  have hs := int_symm hp
  have hq : (toR (Dᵀ * Q * D)).PosSemidef := by
    rw [toR_prod,toR_prod,toR_transpose,← conjTranspose_eq_transpose_of_trivial]
    exact hp.conjTranspose_mul_mul_same _
  refine ⟨?_,hq,?_,?_⟩
  · rw [←toR_prod,h.back]
    change (Int.castRingHom ℝ).mapMatrix 1 = _
    exact map_one _
  · have he := hq.det_nonneg
    rw [toR_det] at he ⊢
    have hz : 0 ≤ (Dᵀ * Q * D).det := by exact_mod_cast he
    have hn := nonsingular hs h
    have hl : 1 ≤ (Dᵀ * Q * D).det := by omega
    exact_mod_cast hl
  · rw [←toR_transpose,←toR_prod,←toR_prod,rewrite_form hs h]

theorem recover_null (h : Split Q C D) (hp : (toR Q).PosSemidef)
    {x : ι → ℝ} (hx : toR Q *ᵥ x = 0) : toR C *ᵥ x = 0 := by
  obtain ⟨hu,_,hd,he⟩ := lift_section h hp
  have hi : Function.Injective (toR (Dᵀ * Q * D)).mulVec := by
    apply mulVec_injective_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hd)
  have hf := congrArg ((toR D)ᵀ *ᵥ ·) hx
  rw [mulVec_zero,← he, mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
     ← transpose_mul,hu,transpose_one,one_mul,←mulVec_mulVec] at hf
  apply hi
  rwa [mulVec_zero]

end
end TestCost
