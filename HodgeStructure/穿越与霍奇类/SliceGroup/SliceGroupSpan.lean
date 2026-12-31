import SliceGroupLie
import Mathlib.Algebra.Module.BigOperators

noncomputable section
namespace SliceGroup
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {B : LinearMap.BilinForm K E} {s : K}

variable {J : Type*} [Fintype J]

def operator (B : LinearMap.BilinForm K E) (u v : J → E) : E →ₗ[K] E :=
  ∑ j, (B (v j)).smulRight (u j)

theorem operator_apply (u v : J → E) (x : E) :
    operator B u v x = ∑ j, B (v j) x • u j := by
  simp only [operator,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem trace_dual (hb : ∀ x y, B x y = s * B y x) (u v : J → E) (x y : E) :
    B (operator B u v x) y = B x ((s • operator B v u) y) := by
  rw [operator_apply,LinearMap.smul_apply,operator_apply,← LinearMap.flip_apply,
    map_sum,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.flip_apply,map_smul,LinearMap.smul_apply,map_smul,map_smul]
  simp only [smul_eq_mul]
  rw [hb (v j) x]
  ring

theorem sum_cross (u v : J → E) :
    (∑ j, cross B s (v j) (u j)) = operator B u v - s • operator B v u := by
  simp only [cross,operator,Finset.sum_sub_distrib,Finset.smul_sum]

theorem skew_sum (hb : ∀ x y, B x y = s * B y x)
    (hn : ∀ z, (∀ x, B x z = 0) → z = 0) (u v : J → E) (hz : skew B (operator B u v)) :
    (∑ j, cross B s (v j) (u j)) = (2:K) • operator B u v := by
  have H : operator B u v + s • operator B v u = 0 := by
    ext y
    apply hn
    intro x
    rw [LinearMap.add_apply, map_add, ← trace_dual hb, hz, add_neg_cancel]
  rw [sum_cross, (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans H)),sub_neg_eq_add,two_smul]

variable {L : Submodule K (E →ₗ[K] E)} {V R : Submodule K E}
variable (hs : s*s=1) (hb : ∀ x y, B x y = s * B y x)
variable (orth : ∀ v ∈ V, ∀ a ∈ R, B v a = 0)
  (unitPair : ∃ v ∈ V, ∃ w ∈ V, B v w = 1)
  (inside : ∀ v ∈ V, ∀ w ∈ V, cross B s v w ∈ L)
  (mix : ∀ v ∈ V, ∀ a ∈ R, cross B s v a ∈ L)
  (closed : ∀ X ∈ L, ∀ Y ∈ L, bracket X Y ∈ L)

include hs hb orth unitPair inside mix closed in
theorem skew_join (h2 : (2:K) ≠ 0)
    (hn : ∀ z, (∀ x, B x z = 0) → z = 0) (u v : J → E)
    (hu : ∀ j, u j ∈ V ⊔ R) (hv : ∀ j, v j ∈ V ⊔ R)
    (hz : skew B (operator B u v)) : operator B u v ∈ L := by
  have hm : (∑ j, cross B s (v j) (u j)) ∈ L :=
    L.sum_mem fun j _ => join_blocks hs hb orth unitPair inside mix closed _ (hv j) _ (hu j)
  rw [skew_sum hb hn u v hz] at hm
  exact (L.smul_mem_iff h2).mp hm

end SliceGroup
