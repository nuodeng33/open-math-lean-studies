import Prop47ActualDiskFrameLift
import Prop47ActualSphereFiber
import Mathlib.Topology.Homotopy.Basic

namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- The literal degree-drop sphere in the actual 25-ball, indexing the
coordinates of X^7,...,X^31 without altering any coefficients. -/
def prop47TailIndex (i:Fin 25):Fin 33:=⟨i.val+7,by omega⟩

def prop47DiskBoundaryVec (P:DropSphere24):EuclideanSpace ℝ (Fin 25):=
  WithLp.toLp 2 (fun i=>P.val (prop47TailIndex i))

lemma prop47DiskBoundaryVec_norm (P:DropSphere24):‖prop47DiskBoundaryVec P‖=1 := by
  have hs:‖prop47DiskBoundaryVec P‖^2=1:=by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i:Fin 25,(P.val (prop47TailIndex i))^2)=1
    let s:Finset (Fin 33):=Finset.univ.filter (fun k=>7≤k.val ∧ k.val<32)
    have hsum:(∑ i:Fin 25,(P.val (prop47TailIndex i))^2)=∑ k∈s,(P.val k)^2:=by
      refine Finset.sum_bij (fun i _=>prop47TailIndex i) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [prop47TailIndex];omega⟩
      · intro i hi j hj h
        apply Fin.ext
        have hh:=congrArg Fin.val h
        dsimp [prop47TailIndex] at hh
        omega
      · intro k hk
        have h:7≤k.val ∧ k.val<32:=(Finset.mem_filter.mp hk).2
        refine ⟨⟨k.val-7,by omega⟩,Finset.mem_univ _,?_⟩
        apply Fin.ext
        dsimp [prop47TailIndex]
        omega
      · intro i hi
        rfl
    have hfull:(∑ k∈s,(P.val k)^2)=∑ k:Fin 33,(P.val k)^2:=by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hks
      have hout:¬ (7≤k.val ∧ k.val<32):=fun h=>hks (Finset.mem_filter.mpr ⟨hk,h⟩)
      have hz:P.val k=0:=by
        by_cases hl:k.val≤6
        · exact P.property.1 k hl
        · have he:k=Fin.last 32:=Fin.ext (by simp;omega)
          rw [he]
          exact P.property.2.1
      rw [hz]
      norm_num
    rw [hsum,hfull]
    have hn:=P.property.2.2
    unfold normSq33 dot33 at hn
    simpa only [pow_two] using hn
  nlinarith [norm_nonneg (prop47DiskBoundaryVec P)]

def prop47DiskBoundary : C(DropSphere24,Prop47Disk25) where
  toFun P:=⟨prop47DiskBoundaryVec P,by
    rw [Metric.mem_closedBall,dist_zero_right,prop47DiskBoundaryVec_norm]⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    unfold prop47DiskBoundaryVec
    have h:Continuous (fun P:DropSphere24=>fun i:Fin 25=>P.val (prop47TailIndex i)) :=
      continuous_pi fun i=>(continuous_apply (prop47TailIndex i)).comp continuous_subtypeVal
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 25=>ℝ)).comp h

/-- Any actual continuous disk extension restricts to a nullhomotopic map
on the literal degree-drop sphere, by radial contraction inside the disk. -/
def prop47DiskBoundaryHomotopy {Y:Type*} [TopologicalSpace Y]
    (F:C(Prop47Disk25,Y)):
    ContinuousMap.Homotopy (F.comp prop47DiskBoundary)
      (ContinuousMap.const _ (F ⟨0,by simp⟩)) where
  toFun z:=F ⟨(1-(z.1:ℝ)) • (prop47DiskBoundary z.2).val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
    change (1-(z.1:ℝ))*‖prop47DiskBoundaryVec z.2‖≤1
    rw [prop47DiskBoundaryVec_norm,mul_one]
    linarith [z.1.property.1]⟩
  continuous_toFun:=by
    apply F.continuous.comp
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp (prop47DiskBoundary.continuous.comp continuous_snd))
  map_zero_left P:=by
    change F _=F (prop47DiskBoundary P)
    congr 1
    apply Subtype.ext
    simp
  map_one_left P:=by simp

#print axioms prop47DiskBoundaryVec_norm
#print axioms prop47DiskBoundary
#print axioms prop47DiskBoundaryHomotopy
end
end MultiplicationBudget.DropUnion
