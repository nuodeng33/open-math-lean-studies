import CrossingReadout
import PhysicalRadicalSeven

/-! The original model, its active target and the seven chart tests. -/
namespace StructureCompetition.Physical45.CompensationRoots
open Transition45 Marks45 Filter Topology Set
open MF25.Crossing44
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

def targetLinear : Params →L[ℝ] Active :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun q => active_split.symm (q.1.2.2,q.2)
    map_add' := fun q r => map_add active_split.symm (q.1.2.2,q.2) (r.1.2.2,r.2)
    map_smul' := fun c q => map_smul active_split.symm c (q.1.2.2,q.2)
  } : Params →ₗ[ℝ] Active)

def transitionTarget (q : Params) : Active := active_split.symm (q.1.2.2,q.2)
theorem targetLinear_eq (q : Params) : targetLinear q = transitionTarget q := rfl

def transitionSystem (a b c : ℝ) (z : Source Marks45.Chart) : Active :=
  model (physicalTable a b c z.1.1.1) z.2 - transitionTarget z.1

def Sys (y : Center) := transitionSystem y.a y.b y.c
def Shp (y : Center) (z : Source Marks45.Chart) := shape (y.tableAt z.1.1.1) z.2
def positionProduct (z : Source Marks45.Chart) : ℝ := z.2.2.2.2.2
def validChart : Set (Source Marks45.Chart) := {z | Strict z.2}

def sigmaCLM : Marks45.Chart →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun z => z.2.2.2.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } : Marks45.Chart →ₗ[ℝ] ℝ)

def piCLM : Marks45.Chart →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun z => z.2.2.2.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  } : Marks45.Chart →ₗ[ℝ] ℝ)

def rootParams (w : Cubic) : Params := ((0,along0 w),init4 w)

theorem transition_nil_center (a b c : ℝ) (w : Cubic) (z : Marks45.Chart) (e : Extra)
    (hz : model 0 z = nil w) :
    transitionSystem a b c (((0,(e,(along0 w).2)),init4 w),z) = 0 := by
  have he := nil_split w (init4 w)
  rw [layer_initial] at he
  change model (physicalTable a b c 0) z - active_split.symm ((along0 w).2,init4 w) = 0
  rw [table_zero,hz,← he,active_split.symm_apply_apply,sub_self]

theorem transition_model_analytic (a b c : ℝ) (z : Source Marks45.Chart) :
    AnalyticAt ℝ (transitionSystem a b c) z := by
  have h := (model_path a b c).contDiffAt (x:=(z.1.1.1,z.2))
  have e : AnalyticAt ℝ (fun q : Source Marks45.Chart => (q.1.1.1,q.2)) z :=
    (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_snd
  exact (h.analyticAt.comp_of_eq e rfl).sub ((targetLinear.analyticAt _).comp analyticAt_fst)

set_option maxHeartbeats 1400000 in
theorem transition_shape_analytic (a b c : ℝ) (z : Source Marks45.Chart) :
    AnalyticAt ℝ (fun q : Source Marks45.Chart => shape (physicalTable a b c q.1.1.1) q.2) z := by
  have h := (shape_path a b c).contDiffAt (x:=(z.1.1.1,z.2))
  have e : AnalyticAt ℝ (fun q : Source Marks45.Chart => (q.1.1.1,q.2)) z :=
    (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_snd
  have eq := h.analyticAt.comp_of_eq e rfl
  unfold Function.comp at eq
  exact eq

theorem position_product_analytic (z : Source Marks45.Chart) : AnalyticAt ℝ positionProduct z :=
  (piCLM.analyticAt _).comp analyticAt_snd

def actualNormals (a b c : ℝ) (q : Params) (z : Site → Marks45.Chart)
    (L : Fin 3 → Active →L[ℝ] ℝ) (i : Fin 4) (v : Params) : ℝ :=
  Fin.cases (piCLM (motion (transitionSystem a b c) q (z contactSite) v))
    (fun j => L j (fderiv ℝ (transitionSystem a b c) (q,z (mixed j)) (v,0))) i

theorem seven_tests_of_actual {a b c : ℝ} {q : Params} {z : Site → Marks45.Chart}
    (L : Fin 3 → Active →L[ℝ] ℝ)
    (sep : Function.Injective z)
    (reg : ∀ i, RegularTest (transitionSystem a b c) q (z (.inl i)))
    (ord : ∀ i, Strict (z (ordinary i)))
    (zero : (z contactSite).2.2.2.1 = 0 ∧
      (z contactSite).2.2.2.2 = 0 ∧ pivot (z contactSite).1 ≠ 0)
    (guard : ∀ j, Strict (z (mixed j)))
    (fold : ∀ j, MixedTest (transitionSystem a b c) q (z (mixed j))
      (actualNormals a b c q z L j.succ)) :
    SevenTests (transitionSystem a b c) validChart sigmaCLM piCLM q z
      (actualNormals a b c q z L) := by
  have openG : IsOpen validChart := strict_open.preimage continuous_snd
  refine ⟨sep,reg,fun i => openG.mem_nhds (ord i),?_,⟨zero.1,zero.2.1⟩,
    fun _ => rfl,fun i => openG.mem_nhds (guard i),fold⟩
  let U := {x : Marks45.Chart | armGuard x (minus x)} ∩
    ({x : Marks45.Chart | armGuard x (plus x)} ∩ {x : Marks45.Chart | pivot x.1 ≠ 0})
  have hu : IsOpen U := by
    unfold U
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · unfold armGuard minus discriminant interpolate
      exact isOpen_lt continuous_const (by fun_prop)
    · unfold armGuard plus discriminant interpolate
      exact isOpen_lt continuous_const (by fun_prop)
    unfold pivot shiftU shiftSq
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have hm : z contactSite ∈ U := by
    refine ⟨?_,?_,zero.2.2⟩
    · simp [armGuard,minus,discriminant,zero.1,zero.2.1]
    simp [armGuard,plus,discriminant,zero.1,zero.2.1]
  have hh : Prod.snd ⁻¹' U ∈ 𝓝 (q,z contactSite) := (hu.preimage continuous_snd).mem_nhds hm
  filter_upwards [hh] with x hx
  change Strict x.2 ↔ 0 < discriminant x.2
  exact ⟨fun h => h.distinct,fun h => strict_iff.mpr ⟨h,hx⟩⟩

#print axioms transition_nil_center
#print axioms transition_model_analytic
#print axioms seven_tests_of_actual
end
end StructureCompetition.Physical45.CompensationRoots
