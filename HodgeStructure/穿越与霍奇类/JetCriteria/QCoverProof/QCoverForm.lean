import QCoverData

namespace QCover
namespace Data
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Data K V)

def b : D.M →ₗ[K] D.M →ₗ[K] K :=
  (D.B.comp (D.j.comp D.M.subtype)).compl₂ D.M.subtype

theorem bRule (x y : D.M) : D.b x y = D.B (D.j x) y := rfl

theorem swapped (x y : D.M) : D.b y x = (-1:K) * D.b x y := by
  rw [D.bRule,D.bRule,←D.bj (D.j y) x,D.jj,map_neg,LinearMap.neg_apply,
      D.symm (D.j x) y,neg_one_mul]

variable [CharZero K]

theorem isotropic (x y : D.M) : D.B x y = 0 := by
  have h := D.bi x y
  rw [D.first,D.first,map_smul,map_smul,LinearMap.smul_apply,smul_smul,D.zz,neg_one_smul] at h
  exact neg_eq_self.mp h

theorem separated (x : D.M) (h : ∀ y, D.b x y = 0) : x=0 := by
  have t : D.j x = 0 := by
    apply D.sep
    intro v
    rw [←D.recover v,map_sub,D.bj,D.isotropic,sub_zero]
    exact h (D.p v)
  have z := D.jj x
  rw [t,map_zero] at z
  exact Subtype.ext (neg_eq_zero.mp z.symm)


structure Motion where
  f : V ≃ₗ[K] V
  ci : ∀ x, D.i (f x) = f (D.i x)
  cj : ∀ x, D.j (f x) = f (D.j x)
  iso : ∀ x y, D.B (f x) (f y) = D.B x y

variable (g : D.Motion)
noncomputable def red : D.M ≃ₗ[K] D.M where
  toFun x := ⟨g.f x,(D.member _).mpr (by rw [g.ci,D.first,map_smul])⟩
  invFun x := ⟨g.f.symm x,(D.member _).mpr (by
    apply g.f.injective
    rw [←g.ci,g.f.apply_symm_apply,D.first,map_smul,g.f.apply_symm_apply])⟩
  map_add' x y := Subtype.ext (map_add g.f (x:V) (y:V))
  map_smul' c x := Subtype.ext (map_smul g.f c (x:V))
  left_inv x := Subtype.ext (g.f.symm_apply_apply x)
  right_inv x := Subtype.ext (g.f.apply_symm_apply x)

omit [CharZero K] in
theorem isometry (x y : D.M) : D.b (D.red g x) (D.red g y) = D.b x y := by
  change D.B (D.j (g.f x)) (g.f y) = D.B (D.j x) y
  rw [g.cj,g.iso]

omit [CharZero K] in
theorem equivP (v : V) : D.p (g.f v) = D.red g (D.p v) := by
  apply Subtype.ext
  change (D.p (g.f v):V) = g.f (D.p v)
  rw [D.pRule,D.pRule,g.ci,map_smul,map_sub,map_smul]

end Data
end QCover
