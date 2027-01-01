import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

namespace QCover

structure Data (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  z : K
  zz : z*z = -1
  i : Module.End K V
  j : Module.End K V
  ii : ∀ x, i (i x) = -x
  jj : ∀ x, j (j x) = -x
  ij : ∀ x, i (j x) = -j (i x)
  B : V →ₗ[K] V →ₗ[K] K
  symm : ∀ x y, B y x = B x y
  sep : ∀ x, (∀ y, B x y = 0) → x = 0
  bi : ∀ x y, B (i x) (i y) = B x y
  bj : ∀ x y, B (j x) (j y) = B x y

namespace Data
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Data K V)

def M : Submodule K V := LinearMap.ker (D.i - D.z • LinearMap.id)

theorem member (x : V) : x ∈ D.M ↔ D.i x = D.z • x := by
  simp [M, LinearMap.mem_ker, sub_eq_zero]

theorem first (x : D.M) : D.i x = D.z • (x:V) :=
  (D.member x).mp x.property

theorem second (x : D.M) : D.i (D.j x) = -(D.z • D.j x) := by
  rw [D.ij,D.first,map_smul]

noncomputable def p : V →ₗ[K] D.M :=
  ((2:K)⁻¹ • (LinearMap.id - D.z • D.i)).codRestrict _ (by
    intro v
    apply (D.member _).mpr
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,
      map_sub,D.ii,smul_neg,sub_neg_eq_add]
    rw [smul_comm D.z (2:K)⁻¹, smul_sub, smul_smul D.z D.z, D.zz, neg_one_smul,
      sub_neg_eq_add, add_comm])

theorem pRule (x : V) : (D.p x:V) = (2:K)⁻¹ • (x - D.z • D.i x) := rfl

variable [CharZero K]

theorem sectionP (x : D.M) : D.p x = x := by
  apply Subtype.ext
  rw [D.pRule,D.first,smul_smul,D.zz,neg_one_smul,sub_neg_eq_add,← two_smul K,
    smul_smul, inv_mul_cancel₀ (two_ne_zero (α:=K)), one_smul]

omit [CharZero K] in
theorem crossP (x : D.M) : D.p (D.j x) = 0 := by
  apply Subtype.ext
  rw [D.pRule, D.second, smul_neg, smul_smul,D.zz, neg_one_smul,neg_neg,sub_self,smul_zero]
  rfl

theorem recover (x : V) : (D.p x:V) - D.j (D.p (D.j x)) = x := by
  rw [D.pRule,D.pRule,map_smul,map_sub,map_smul,D.ij,map_neg,D.jj,D.jj,
     neg_neg,← smul_sub]
  rw [show x - D.z • D.i x - (-x - D.z • D.i x) = x + x by abel]
  rw [← two_smul K, smul_smul, inv_mul_cancel₀ (two_ne_zero (α:=K)), one_smul]

noncomputable def assemble : (D.M × D.M) ≃ₗ[K] V where
  toFun x := (x.1:V) + D.j x.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,map_smul,smul_add,
      RingHom.id_apply]
  invFun v := (D.p v, -D.p (D.j v))
  left_inv x := by
    simp only [map_add, D.sectionP, D.crossP,D.jj,map_neg,add_zero,
      zero_add,neg_neg]
  right_inv x := by
    simp only [Submodule.coe_neg,map_neg,← sub_eq_add_neg,D.recover]

theorem hasVector [Nontrivial V] : Nontrivial D.M := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  by_contra! h
  have hx₁ : D.p x = 0 := Subsingleton.elim _ _
  have hx₂ : D.p (D.j x) = 0 := Subsingleton.elim _ _
  have t := D.recover x
  rw [hx₁,hx₂,Submodule.coe_zero,map_zero,sub_zero] at t
  exact hx t.symm

end Data
end QCover
