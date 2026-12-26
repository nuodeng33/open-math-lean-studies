module

public import TensorFrontiers.TR10.Basic
public import StructureCompetition.MenuError
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Measure the border obstruction by the monograph's adaptive menu limit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology StructureCompetition
open scoped Classical

namespace TensorFrontiers.TR10


variable {d n r : ℕ}

/-- The target set includes every ordinary degeneration in the symmetric
subspace, regardless of whether its approximating tensors are symmetric. -/
def arena (d n r : ℕ) : Set (Tensor d n) :=
  {T | ‖T‖ ≤ 1 ∧ Symmetric T ∧ Border T r}

/-- Commit to r power directions before seeing the target. Only their
complex output weights are adjustable. -/
def menus (d n r : ℕ) (V : Fin r → Fin n → ℂ) : Set (Tensor d n) :=
  Set.range (fun c => powers d (c,V))

def defect (d n r : ℕ) : ℝ := W_inf (menus d n r) (arena d n r)

theorem menu_nonempty (d n r : ℕ) (V) : (menus d n r V).Nonempty := ⟨_,0,rfl⟩

theorem union_menus (d n r : ℕ) :
    (⋃ V, menus d n r V) = Set.range (powers d (n := n) (r := r)) := by
  ext T
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨V,c,rfl⟩
    exact ⟨(c,V),rfl⟩
  rintro ⟨⟨c,V⟩,rfl⟩
  exact ⟨V,c,rfl⟩

theorem global_menus (d n r : ℕ) :
    globalClosure (menus d n r) = {T | SymBorder T r} := by
  rw [globalClosure,union_menus]
  rfl

theorem closed_sym (d n : ℕ) : IsClosed {T : Tensor d n | Symmetric T} := by
  simp only [Symmetric, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (continuous_apply _)

theorem compact_arena (d n r : ℕ) : IsCompact (arena d n r) := by
  have he : arena d n r = Metric.closedBall 0 1 ∩
      ({T | Symmetric T} ∩ closure (Set.range (cp (r := r)))) := by
    ext T
    simp [arena,Metric.mem_closedBall,Border]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right ((closed_sym d n).inter isClosed_closure)

theorem nonempty_arena (hd : 0 < d) (n r : ℕ) : (arena d n r).Nonempty := by
  have hz : powers d (0 : Powers n r) = 0 := by
    funext a
    simp [powers]
  have hb : SymBorder (0 : Tensor d n) r := subset_closure ⟨_, hz⟩
  exact ⟨0, by simp, hb.symmetric, hb.border hd⟩

theorem menu_limit (hd : 0 < d) (n r : ℕ) :
    Tendsto (fun j => W (menus d n r) (arena d n r) j) atTop (𝓝 (defect d n r)) :=
  tendsto_W_atTop _ (compact_arena d n r) (nonempty_arena hd n r) (menu_nonempty d n r)

theorem defect_max (hd : 0 < d) (n r : ℕ) :
    ∃ T ∈ arena d n r, Metric.infDist T (Set.range (powers d (n := n) (r := r))) =
      defect d n r ∧ ∀ Y ∈ arena d n r,
      Metric.infDist Y (Set.range (powers d (n := n) (r := r))) ≤ defect d n r := by
  have h := exists_max_infDist_globalClosure (menus d n r)
    (compact_arena d n r) (nonempty_arena hd n r)
  simpa only [defect, globalClosure, union_menus, Metric.infDist_closure] using h

theorem defect_nonneg (hd : 0 < d) (n r : ℕ) : 0 ≤ defect d n r := by
  obtain ⟨_,_,h,_⟩ := defect_max hd n r
  exact h ▸ Metric.infDist_nonneg

theorem Border.scale {T : Tensor d n} (hd : 0 < d) (h : Border T r) (c : ℂ) :
    Border (c • T) r := by
  let i₀ : Fin d := ⟨0,hd⟩
  obtain ⟨A,hA⟩ := (border_iff T r).mp h
  let B : ℕ → Factors d n r := fun t j i k => (if i = i₀ then c else 1) * A t j i k
  refine (border_iff _ _).mpr ⟨B, (hA.const_smul c).congr' ?_⟩
  refine Eventually.of_forall fun t => ?_
  funext a
  simp only [B,cp,Finset.prod_mul_distrib]
  simp [cp, Finset.mul_sum]

theorem SymBorder.scale {T : Tensor d n} (h : SymBorder T r) (c : ℂ) :
    SymBorder (c • T) r := by
  obtain ⟨B,hB⟩ := (symBorder_iff T r).mp h
  refine (symBorder_iff _ _).mpr
    ⟨fun t => (c • (B t).1,(B t).2), (hB.const_smul c).congr' ?_⟩
  refine Eventually.of_forall fun t => ?_
  funext a
  simp [powers, Finset.mul_sum, mul_assoc]

theorem defect_zero_iff (hd : 0 < d) (n r : ℕ) :
    defect d n r = 0 ↔
    ∀ T : Tensor d n, Symmetric T → Border T r → SymBorder T r := by
  obtain ⟨Y,hY,hEq,hUpper⟩ := defect_max hd n r
  have hm (X : Tensor d n) : SymBorder X r ↔
      Metric.infDist X (Set.range (powers d (n := n) (r := r))) = 0 :=
    Metric.mem_closure_iff_infDist_zero (Set.range_nonempty _)
  constructor
  · intro hz T hsym hb
    let c := (↑(‖T‖ + 1) : ℂ)
    have h0 : 0 < ‖T‖ + 1 := by positivity
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
    have ha : c⁻¹ • T ∈ arena d n r := by
      refine ⟨?_, fun π a => ?_, hb.scale hd _⟩
      · rw [norm_smul,norm_inv,show ‖c‖ = ‖T‖ + 1 from Complex.norm_of_nonneg h0.le]
        exact (inv_mul_le_iff₀ h0).mpr (by linarith)
      · simp [hsym π a]
    have hs := (hm _).mpr (le_antisymm ((hUpper _ ha).trans_eq hz) Metric.infDist_nonneg)
    simpa [smul_inv_smul₀ hc] using hs.scale c
  intro h
  exact hEq.symm.trans ((hm Y).mp (h Y hY.2.1 hY.2.2))

theorem comon_iff_zero (hd : 0 < d) (n : ℕ) :
    Comon d n ↔ ∀ r ≤ Fintype.card (Word d n), defect d n r = 0 := by
  simp_rw [comon_finite hd, defect_zero_iff hd]

end TensorFrontiers.TR10
