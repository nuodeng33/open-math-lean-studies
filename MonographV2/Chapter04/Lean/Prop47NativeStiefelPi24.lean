import Prop47NativeJLift
import TauCeti.Topology.Homotopy.SerreFibration.Exact
import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast
namespace MultiplicationBudget.DropUnion
open Set Topology
open TauCeti.finiteOrthonormalFrame
open TopCat
noncomputable section
set_option maxRecDepth 1400

/-- Actual forgetful maps between the standard coordinate Stiefel manifolds. -/
def prop47p6 : TopCat.of (Prop47NativeFrame 7) ⟶ TopCat.of (Prop47NativeFrame 6) :=
  TopCat.ofHom ⟨forgetLast,continuous_forgetLast⟩
def prop47p7 : TopCat.of (Prop47NativeFrame 8) ⟶ TopCat.of (Prop47NativeFrame 7) :=
  TopCat.ofHom ⟨forgetLast,continuous_forgetLast⟩

lemma prop47p6Standard : prop47p6.hom prop47Standard7=prop47Standard6 := prop47Forget_standard7
lemma prop47p7Standard : prop47p7.hom prop47Standard8=prop47Standard7 := prop47Forget_standard8

abbrev prop47p6Base : prop47p6.fiber prop47Standard6 :=
  ⟨prop47Standard7,Set.mem_singleton_iff.2 prop47Forget_standard7⟩
abbrev prop47p7Base : prop47p7.fiber prop47Standard7 :=
  ⟨prop47Standard8,Set.mem_singleton_iff.2 prop47Forget_standard8⟩

def prop47NativeFiber6Equiv : prop47p6.fiber prop47Standard6 ≃ₜ Prop47NativeFiber6 :=
  (Homeomorph.refl _).subtype fun _=>Iff.rfl

def prop47Lift6 : C(prop47p6.fiber prop47Standard6,Prop47NativeFrame 8) :=
  ⟨prop47NativeJLift ∘ prop47NativeFiber6Equiv,
    prop47NativeJLift_continuous.comp prop47NativeFiber6Equiv.continuous_toFun⟩

lemma prop47Lift6_base : prop47Lift6 prop47p6Base=prop47Standard8 :=
  prop47NativeJLift_base

lemma prop47Lift6_forget : prop47p7.hom.comp prop47Lift6=(prop47p6.fiberι prop47Standard6).hom := by
  apply ContinuousMap.ext
  intro q
  exact prop47NativeJLift_forget (prop47NativeFiber6Equiv q)

lemma prop47p6_serre : TauCeti.TopCat.serreFibrations prop47p6 := forgetLast_mem_serreFibrations
lemma prop47p7_serre : TauCeti.TopCat.serreFibrations prop47p7 := forgetLast_mem_serreFibrations

/-- Every actual pi25 element of V7 lifts to V8: first use pi25(V6)=0 and
exactness to read it in the S25 fiber, then use explicit J on that fiber. -/
theorem prop47_pi25_forget_surjective : Function.Surjective
    (HomotopyGroup.map (N:=Option (Fin 24)) prop47p7.hom prop47p7Standard) := by
  intro a
  have hSub : Subsingleton (HomotopyGroup (Option (Fin 24)) (Prop47NativeFrame 6) prop47Standard6) :=
    subsingleton_homotopyGroup_real (by simp) prop47Standard6
  have ha:HomotopyGroup.map prop47p6.hom prop47p6Standard a=⟦GenLoop.const⟧:=@Subsingleton.elim _ hSub _ _
  obtain ⟨b,hb⟩:a∈range (HomotopyGroup.map (prop47p6.fiberι prop47Standard6).hom
      (TopCat.Hom.fiberι_apply prop47p6 prop47Standard6 prop47p6Base)):=
    (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff (e:=prop47p6Base) prop47p6_serre).2 ha
  refine ⟨HomotopyGroup.map prop47Lift6 prop47Lift6_base b,?_⟩
  exact (HomotopyGroup.map_comp_apply prop47p7.hom prop47p7Standard prop47Lift6 prop47Lift6_base b).trans
    ((HomotopyGroup.map_congr prop47Lift6_forget _ _ b).trans hb)

/-- The canonical S24 inclusion induces the true pi24 isomorphism into V8.
Injectivity is the now-zero boundary, surjectivity is pi24(V7)=0. -/
theorem prop47_pi24_fiber_bijective : Function.Bijective
    (HomotopyGroup.map (N:=Fin 24) (prop47p7.fiberι prop47Standard7).hom
      (TopCat.Hom.fiberι_apply prop47p7 prop47Standard7 prop47p7Base)) := by
  constructor
  · let m:=HomotopyGroup.mapHom (N:=Fin 24) (prop47p7.fiberι prop47Standard7).hom
        (TopCat.Hom.fiberι_apply prop47p7 prop47Standard7 prop47p7Base)
    change Function.Injective m
    apply (injective_iff_map_eq_one m).2
    intro a ha
    have ha':HomotopyGroup.map (prop47p7.fiberι prop47Standard7).hom
        (TopCat.Hom.fiberι_apply prop47p7 prop47Standard7 prop47p7Base) a=⟦GenLoop.const⟧:=by
      simpa only [m, HomotopyGroup.mapHom_apply, _root_.HomotopyGroup.one_def] using ha
    obtain ⟨b,hb⟩:= (TauCeti.TopCat.mem_range_fibrationBoundary_iff (e:=prop47p7Base) prop47p7_serre).2 ha'
    have hbd:TauCeti.TopCat.fibrationBoundary prop47p7_serre prop47p7Base b=⟦GenLoop.const⟧ :=
      (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq (e:=prop47p7Base) prop47p7_serre).1
        (prop47_pi25_forget_surjective b)
    rw [←hb,hbd,_root_.HomotopyGroup.one_def]
  · intro a
    have hSub : Subsingleton (HomotopyGroup (Fin 24) (Prop47NativeFrame 7) prop47Standard7) :=
      subsingleton_homotopyGroup_real (by simp) prop47Standard7
    have ha:HomotopyGroup.map prop47p7.hom prop47p7Standard a=⟦GenLoop.const⟧:=@Subsingleton.elim _ hSub _ _
    exact (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff (e:=prop47p7Base) prop47p7_serre).2 ha

#print axioms prop47_pi25_forget_surjective
#print axioms prop47_pi24_fiber_bijective
end
end MultiplicationBudget.DropUnion
