import KSFinalSlFace
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace KSFinal
namespace SupportLimit

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

namespace Effective
variable (C : Effective E)

theorem joint {I : Type*} [Fintype I] [Nonempty I] {b : E}
    (p : C.mem b) (x : I → E) (h : ∀ i, x i ∈ C.face b) :
    ∃ y : I × Bool → E, (∀ v, C.mem (y v)) ∧ (∑ v, y v = b) ∧
      Submodule.span ℚ (Set.range x) ≤ Submodule.span ℚ (Set.range y) ∧
      Submodule.span ℚ (Set.range y) ≤ C.face b := by
  choose r hr ha hc using fun i => C.positive p (h i)
  let n := (Fintype.card I : ℚ)
  have hn : 0 < n := by unfold n; positivity
  let a (i : I) := (2*n*r i)⁻¹
  have pos (i : I) : 0 < a i := by have := hr i; unfold a; positivity
  let y : I × Bool → E := fun v =>
    a v.1 • (if v.2 then r v.1 • b + x v.1 else r v.1 • b - x v.1)
  have mem (v : I × Bool) : C.mem (y v) := by
    apply C.scale (pos v.1).le
    split
    · exact ha _
    exact hc _
  have u (i : I) : y (i,true) + y (i,false) = n⁻¹ • b := by
    have aux : a i * (2*r i) = n⁻¹ := by
      have := hr i
      unfold a
      field_simp
    change a i • (r i • b + x i) + a i • (r i • b - x i) = _
    rw [← smul_add,show (r i • b + x i)+(r i • b-x i) = (2*r i) • b by module,
      smul_smul,aux]
  have sum : ∑ v, y v = b := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,u,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (ne_of_gt hn)]
  refine ⟨y,mem,sum,?_,C.supports mem sum⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let W := Submodule.span ℚ (Set.range y)
  have part (v : I × Bool) : y v ∈ W := Submodule.subset_span ⟨v,rfl⟩
  have aux : y (i,true) - y (i,false) = (a i * 2) • x i := by
    change a i • (r i • b + x i) - a i • (r i • b - x i) = _
    module
  have sub := W.sub_mem (part (i,true)) (part (i,false))
  rw [aux] at sub
  have nz : a i * 2 ≠ 0 := by have := pos i; positivity
  have w := W.smul_mem (a i * 2)⁻¹ sub
  rwa [inv_smul_smul₀ nz] at w

end Effective

end SupportLimit
end KSFinal
