import OrbitTransfer

/-! The common coefficient pencil for simultaneous similarity. -/

open Matrix MvPolynomial

namespace KSOrbit

variable {S H K : Type}

def slice (a : S × H × H → K) (s : S) : Matrix H H K :=
  Matrix.of (fun i j => a (s,i,j))

theorem slice_injective (a b : S × H × H → K)
    (h : ∀ s, slice a s = slice b s) : a = b := by
  funext ⟨s,i,j⟩
  exact congrArg (fun M => M i j) (h s)

variable [Field K] [Fintype H] [DecidableEq H]

noncomputable def pencil (a : S × H × H → K) :
    Matrix (S × H × H) (H × H) (MvPolynomial (S × H × H) K) :=
  .of (fun p q =>
    (if p.2.2 = q.2 then X (p.1,p.2.1,q.1) else 0) -
    (if p.2.1 = q.1 then C (a (p.1,q.2,p.2.2)) else 0))

omit [Fintype H] in
theorem pencil_degree (a : S × H × H → K) (i j) :
    (pencil a i j).totalDegree ≤ 1 := by
  simp only [pencil, Matrix.of_apply]
  apply (totalDegree_sub _ _).trans
  apply max_le <;> split <;> simp

theorem pencil_formula (a b : S × H × H → K) (v : H × H → K) (s : S) :
    slice ((pencil a).map (eval b) *ᵥ v) s =
      slice b s * square v - square v * slice a s := by
  ext i j
  simp only [slice, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    pencil, Matrix.sub_apply, Matrix.mul_apply, square, map_sub,
    apply_ite (eval b), eval_X, eval_C, map_zero, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp [ite_mul]
  · rw [Fintype.sum_prod_type]
    simp [mul_comm]

noncomputable def leftOne (g : Matrix H H K) : (H × H → K) →ₗ[K] (H × H → K) where
  toFun v := fun p => (g * square v) p.1 p.2
  map_add' a b := by
    have hs : square (a + b) = square a + square b := rfl
    funext p
    simp only [hs, Matrix.mul_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c a := by
    have hs : square (c • a) = c • square a := rfl
    funext p
    simp only [hs, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

noncomputable def leftAll (g : Matrix H H K) :
    (S × H × H → K) →ₗ[K] (S × H × H → K) where
  toFun a := fun p => (g * slice a p.1) p.2.1 p.2.2
  map_add' a b := by
    have hs (s : S) : slice (a + b) s = slice a s + slice b s := rfl
    funext p
    simp only [hs, Matrix.mul_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c a := by
    have hs (s : S) : slice (c • a) s = c • slice a s := rfl
    funext p
    simp only [hs, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem move_one (g : Matrix H H K) (v : H × H → K) :
    square ((leftOne g).toMatrix' *ᵥ v) = g * square v := by
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  rfl

variable [Fintype S] [DecidableEq S]

theorem move_all (g : Matrix H H K) (v : S × H × H → K) (s : S) :
    slice ((leftAll g).toMatrix' *ᵥ v) s = g * slice v s := by
  rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  rfl

omit [Fintype S] [DecidableEq S] in
theorem pencil_identity (a : S × H × H → K) :
    (pencil a).map (eval a) *ᵥ (fun p => (1 : Matrix H H K) p.1 p.2) = 0 := by
  apply slice_injective
  intro s
  rw [pencil_formula]
  change slice a s * 1 - 1 * slice a s = 0
  rw [Matrix.mul_one, Matrix.one_mul, sub_self]

/-- Simultaneous similarity expressed by one invertible intertwiner. -/
def represents (a b : S × H × H → K) : Prop :=
  ∃ g : Matrix H H K, g.det ≠ 0 ∧ ∀ s, slice b s * g = g * slice a s

theorem pencil_move (a b : S × H × H → K) (hb : represents a b) :
    ∃ P : Matrix (S × H × H) (S × H × H) K,
      ∃ Q : Matrix (H × H) (H × H) K,
      (pencil a).map (eval b) = P * (pencil a).map (eval a) * Q := by
  obtain ⟨g,hg,hw⟩ := hb
  refine ⟨(leftAll g).toMatrix', (leftOne g⁻¹).toMatrix', ?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply slice_injective
  intro s
  rw [pencil_formula, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, move_all,
    pencil_formula, move_one, Matrix.mul_sub, ← Matrix.mul_assoc g (slice a s),
    ← hw, Matrix.mul_assoc (slice b s) g, Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.mpr hg), ← Matrix.mul_assoc g (g⁻¹ * square v),
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hg)]

end KSOrbit