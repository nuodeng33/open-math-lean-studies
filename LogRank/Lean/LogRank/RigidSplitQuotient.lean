module

public import LogRank.RigidSplitKernel
import Mathlib.LinearAlgebra.Dimension.Free

/-! If each residual column has several representations by
individual basis directions modulo U, each independent residual
uses disjoint directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open Module

variable {X Y : Type} [Fintype X] [Fintype Y] {s k : ℕ}

theorem parallel_count {v : Fin s → X → ℝ} (hv : LinearIndependent ℝ v)
    (w : Y → X → ℝ) {U : Submodule ℝ (X → ℝ)}
    (hu : U ≤ Submodule.span ℝ (Set.range w))
    (h : ∀ y, ∃ e : Fin k ↪ Fin s, ∀ j, ∃ c : ℝ, w y - c • v (e j) ∈ U) :
    finrank ℝ (Submodule.span ℝ (Set.range w)) * (k-1) ≤ finrank ℝ U * k := by
  classical
  let W := Submodule.span ℝ (Set.range w)
  obtain ⟨K,b,hb,he,hi⟩ := exists_linearIndependent' ℝ (U.mkQ ∘ w)
  let _ := Fintype.ofInjective b hb
  have hnum : Fintype.card K + finrank ℝ U = finrank ℝ W := by
    have ht := (U.mkQ.domRestrict W).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← W.finrank_map_subtype_eq,
      Submodule.map_comap_subtype,Submodule.ker_mkQ,inf_eq_right.mpr hu] at ht
    have hm : W.map U.mkQ = Submodule.span ℝ (Set.range ((U.mkQ ∘ w) ∘ b)) := by
      rw [he]
      unfold W
      rw [Submodule.map_span,← Set.range_comp]
    rw [hm,finrank_span_eq_card hi] at ht
    exact ht
  choose e h₁ using h
  choose c hh using h₁
  let g : K × Fin k → Fin s := fun p => e (b p.1) p.2
  have hq (i : K) (j : Fin k) :
      ((U.mkQ ∘ w) ∘ b) i = c (b i) j • U.mkQ (v (g (i,j))) := by
    have hm : w (b i) - c (b i) j • v (e (b i) j) ∈ LinearMap.ker U.mkQ := by
      rw [Submodule.ker_mkQ]
      exact hh _ _
    rw [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero] at hm
    exact hm
  have hc (i : K) (j : Fin k) : c (b i) j ≠ 0 := by
    intro heq
    apply hi.ne_zero i
    rw [hq i j,heq,zero_smul]
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hx
    have heq : i = i' := by
      apply hi.eq_of_smul_apply_eq_smul_apply (c (b i') j') (c (b i) j) _ _ (hc _ _)
      rw [hq i j,hq i' j',hx,smul_comm]
    subst i'
    exact Prod.ext rfl ((e (b i)).injective hx)
  have hmem : Submodule.span ℝ (Set.range (v ∘ g)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have ha : w (b i) ∈ W := Submodule.subset_span (Set.mem_range_self _)
    have hs := W.sub_mem ha (hu (hh (b i) j))
    rw [sub_sub_cancel] at hs
    exact (W.smul_mem_iff (hc i j)).mp hs
  have hdim := Submodule.finrank_mono hmem
  rw [finrank_span_eq_card (hv.comp g hg),Fintype.card_prod,Fintype.card_fin] at hdim
  change finrank ℝ W * (k-1) ≤ _
  rw [← hnum,Nat.mul_sub,Nat.mul_one,Nat.add_mul]
  omega

end LogRank.Layers.Split
