import Prop47FrameCore
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Real.Star
import Mathlib.Topology.Instances.Matrix
namespace MultiplicationBudget.DropUnion
open Set Matrix Metric Filter Topology
noncomputable section
set_option maxRecDepth 1400

/-- Actual change of orthonormal frame, row i contains its coefficients in the original frame. -/
def prop47Gauge (S F:Fin 8→E32):Matrix (Fin 8) (Fin 8) ℝ:=fun i j=>dot33 (S j) (F i)

private def prop47DotLin (y:E32):E32→ₗ[ℝ]ℝ where
  toFun x:=dot33 x y
  map_add' x z:=dot33_add_left x z y
  map_smul' c x:=by rw [dot33_smul_left];rfl

/-- Equality of the actual projectors gives the exact coefficient expansion. -/
theorem prop47Gauge_frame_expand {S F:Fin 8→E32} (_hS:IsFrame8 S) (hF:IsFrame8 F)
    (hProj:projOfFrame F=projOfFrame S) (i:Fin 8):
    F i=∑ j:Fin 8,prop47Gauge S F i j • S j := by
  have hmem:F i∈Prop47FrameCore.subspaceOfProj (projOfFrame F):=by
    rw [Prop47FrameCore.subspaceOfProj_projOfFrame hF]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hf:matVec33 (projOfFrame F) (F i)=F i:=(Prop47FrameCore.mem_subspaceOfProj_iff _ _).mp hmem
  rw [hProj,Prop47FrameCore.matVec33_projOfFrame] at hf
  exact hf.symm

/-- The actual coefficient readout is orthogonal, so belongs to the true
unitary (over ℝ, orthogonal) group; not an assumed choice of gauge. -/
theorem prop47Gauge_mem_unitary {S F:Fin 8→E32} (hS:IsFrame8 S) (hF:IsFrame8 F)
    (hProj:projOfFrame F=projOfFrame S):prop47Gauge S F∈Matrix.unitaryGroup (Fin 8) ℝ:=by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_trivial,Matrix.one_apply]
  have hcalc:dot33 (F i) (F j)=∑ k:Fin 8,prop47Gauge S F i k*prop47Gauge S F j k:=by
    conv_lhs=>rw [prop47Gauge_frame_expand hS hF hProj i]
    change prop47DotLin (F j) (∑ k:Fin 8,prop47Gauge S F i k • S k)=_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _=>?_
    rw [map_smul]
    rfl
  exact hcalc.symm.trans (hF i j)

lemma prop47Gauge_continuous : Continuous (fun z:(Fin 8→E32)×(Fin 8→E32)=>prop47Gauge z.1 z.2) := by
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  unfold prop47Gauge dot33
  apply continuous_finsetSum
  intro k _
  have hs:Continuous (fun z:(Fin 8→E32)×(Fin 8→E32)=>z.1 j):=
    (continuous_apply j).comp continuous_fst
  have hf:Continuous (fun z:(Fin 8→E32)×(Fin 8→E32)=>z.2 i):=
    (continuous_apply i).comp continuous_snd
  exact ((continuous_apply k).comp hs).mul ((continuous_apply k).comp hf)

def prop47GaugeAt {X:Type*} (S F:X→Fin 8→E32) (hS:∀ x,IsFrame8 (S x))
    (hF:∀ x,IsFrame8 (F x)) (hProj:∀x,projOfFrame (F x)=projOfFrame (S x)) :
    X→Matrix.unitaryGroup (Fin 8) ℝ:=fun x=>
    ⟨prop47Gauge (S x) (F x),prop47Gauge_mem_unitary (hS x) (hF x) (hProj x)⟩

theorem prop47GaugeAt_continuous {X:Type*} [TopologicalSpace X] (S F:X→Fin 8→E32)
    (hSc:Continuous S) (hFc:Continuous F) (hS:∀ x,IsFrame8 (S x))
    (hF:∀ x,IsFrame8 (F x)) (hProj:∀x,projOfFrame (F x)=projOfFrame (S x)) :
    Continuous (prop47GaugeAt S F hS hF hProj) :=
  (prop47Gauge_continuous.comp (hSc.prodMk hFc)).subtype_mk _

#print axioms prop47Gauge_mem_unitary
#print axioms prop47GaugeAt_continuous
end
end MultiplicationBudget.DropUnion
