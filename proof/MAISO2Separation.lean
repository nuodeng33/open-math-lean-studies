module

public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-! Dual feasibility certificate in a finite model list. Strict separation
of a compact convex image from the negative orthant yields a probability vector. -/
open Set
open scoped BigOperators Classical
namespace MAIS.O2.Sparse
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W]

theorem alternative {T : Set (I → ℝ)} (hn : T.Nonempty) (hc : Convex ℝ T)
    (hk : IsCompact T) (hd : Disjoint (Iic (0 : I → ℝ)) T) :
    ∃ a ∈ stdSimplex ℝ I, ∀ x ∈ T, 0 < ∑ i, a i * x i := by
  obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic 0) isClosed_Iic hc hk hd
  have hu₀ : 0 < u := by simpa using hf 0 (Set.mem_Iic.mpr le_rfl)
  let e := fun i j : I => if i=j then (1:ℝ) else 0
  let w := fun i => f (e i)
  have hw (i : I) : 0 ≤ w i := by
    by_contra! h
    have h₀ : u/w i ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu₀.le h.le
    have h₁ : (u/w i) • e i ≤ 0 := by
      intro j
      change (u/w i)*e i j ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg h₀ (by unfold e; split <;> norm_num)
    have hb := hf _ h₁
    rw [map_smul,smul_eq_mul] at hb
    change u / w i * w i < u at hb
    rw [div_mul_cancel₀ u h.ne] at hb
    exact lt_irrefl _ hb
  have he (x : I → ℝ) : (∑ i, w i*x i) = f x := by
    calc
      _ = f (∑ i, x i • e i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by
        congr 1
        ext j
        simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,mul_ite]
  have ht : 0 < ∑ i, w i := by
    have ha : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
    by_contra! h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp (h.antisymm ha)
    obtain ⟨x,hx⟩ := hn
    have hx' := hu₀.trans (hu.trans (hv x hx))
    rw [← he] at hx'
    simp [fun i => hz i (Finset.mem_univ _)] at hx'
  refine ⟨fun i => w i/(∑ j, w j),⟨fun i => div_nonneg (hw i) ht.le,?_⟩,?_⟩
  · rw [← Finset.sum_div,div_self ht.ne']
  · intro x hx
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,he]
    exact div_pos (hu₀.trans (hu.trans (hv x hx))) ht

#print axioms alternative

end
end MAIS.O2.Sparse
