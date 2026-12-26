import Prop47ActualFrame32Homeo
import Prop47ActualJLift
import TauCeti.Topology.Grassmannian.ForgetLast
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
open scoped InnerProductSpace
open TauCeti.finiteOrthonormalFrame
noncomputable section
set_option maxRecDepth 1400

abbrev Prop47NativeFrame (r:ℕ):=TauCeti.finiteOrthonormalFrame ℝ r 32
abbrev prop47Standard6:Prop47NativeFrame 6:=standard ℝ (by decide)
abbrev prop47Standard7:Prop47NativeFrame 7:=standard ℝ (by decide)
abbrev prop47Standard8:Prop47NativeFrame 8:=standard ℝ (by decide)
abbrev Prop47NativeFiber6:={F:Prop47NativeFrame 7 // forgetLast F=prop47Standard6}

lemma prop47Forget_standard7:forgetLast prop47Standard7=prop47Standard6:=by
  ext i k
  simp [prop47Standard7,prop47Standard6,forgetLast,standard,Pi.single_apply]

lemma prop47Forget_standard8:forgetLast prop47Standard8=prop47Standard7:=by
  ext i k
  simp [prop47Standard8,prop47Standard7,forgetLast,standard,Pi.single_apply]

abbrev prop47Fiber6Base:Prop47NativeFiber6:=⟨prop47Standard7,prop47Forget_standard7⟩

def prop47Fiber6Tail (F:Prop47NativeFiber6):E32:=prop47Append32 (F.val.val (Fin.last 6))

lemma prop47Fiber6_standard (F:Prop47NativeFiber6) (i:Fin 6):
    F.val.val i.castSucc=Pi.single (Fin.castLE (show 6≤32 by decide) i) 1:=by
  exact congrArg (fun f:Prop47NativeFrame 6=>f.val i) F.property

lemma prop47Fiber6Tail_support (F:Prop47NativeFiber6):Prop47TailSupport (prop47Fiber6Tail F):=by
  intro k hk
  rcases hk with hlow|htop
  · let i:Fin 6:=⟨k.val,hlow⟩
    have h:=F.val.property.inner_eq_zero (Fin.castSucc_ne_last i)
    rw [prop47Fiber6_standard F i,PiLp.toLp_single,EuclideanSpace.inner_single_left] at h
    have hh:F.val.val (Fin.last 6) (Fin.castLE (show 6≤32 by decide) i)=0:=by simpa using h
    have hcast:(Fin.castLE (show 6≤32 by decide) i).castSucc=k:=Fin.ext rfl
    rw [←hcast]
    simpa only [prop47Fiber6Tail,prop47Append32,Fin.snoc_castSucc] using hh
  · have he:k=Fin.last 32:=Fin.ext htop
    rw [he]
    exact prop47Append32_last _

lemma prop47Fiber6Tail_unit (F:Prop47NativeFiber6):normSq33 (prop47Fiber6Tail F)=1:=by
  let v:=prop47Fiber6Tail F
  have hv:inPi31 v:=prop47Append32_last _
  change dot33 v v=1
  rw [←prop47Drop32_inner hv hv]
  change ⟪(WithLp.toLp 2 (prop47Drop32 (prop47Append32 (F.val.val (Fin.last 6)))):EuclideanSpace ℝ (Fin 32)), _⟫_ℝ=1
  rw [prop47Drop32_append]
  have h:⟪(WithLp.toLp 2 (F.val.val (Fin.last 6)):EuclideanSpace ℝ (Fin 32)),(WithLp.toLp 2 (F.val.val (Fin.last 6)):EuclideanSpace ℝ (Fin 32))⟫_ℝ=1:=by
    simpa using (orthonormal_iff_ite.mp F.val.property) (Fin.last 6) (Fin.last 6)
  simpa [v,prop47Fiber6Tail,prop47Drop32_append] using h

/-- Genuine lift of the original S25 fiber into V8 by the actual coordinate J
rotation: v is taken to (e0,...,e5,v,Jv), not a presumed bundle section. -/
def prop47NativeJLift (F:Prop47NativeFiber6):Prop47NativeFrame 8:=
  prop47Frame32Homeo ⟨prop47JLiftingFrame (prop47Fiber6Tail F),
    prop47JLiftingFrame_valid _ (prop47Fiber6Tail_support F) (prop47Fiber6Tail_unit F)⟩

lemma prop47NativeJLift_continuous:Continuous prop47NativeJLift:=by
  have hv:Continuous prop47Fiber6Tail:=prop47Append32_continuous.comp
    ((continuous_apply (Fin.last 6)).comp (continuous_subtypeVal.comp continuous_subtypeVal))
  exact prop47Frame32Homeo.continuous_toFun.comp ((prop47JLiftingFrame_continuous.comp hv).subtype_mk _)

lemma prop47NativeJLift_forget (F:Prop47NativeFiber6):forgetLast (prop47NativeJLift F)=F.val:=by
  ext i k
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change prop47Drop32 (prop47JLiftingFrame (prop47Fiber6Tail F) (Fin.last 6).castSucc) k=F.val.val (Fin.last 6) k
    simp [prop47JLiftingFrame,prop47Fiber6Tail,prop47Drop32_append]
  · change prop47Drop32 (prop47JLiftingFrame (prop47Fiber6Tail F) j.castSucc.castSucc) k=F.val.val j.castSucc k
    have h:j.val<6:=j.isLt
    rw [prop47Fiber6_standard F j]
    simp [prop47JLiftingFrame,h,prop47Drop32,ebasis,Pi.single_apply,Fin.ext_iff]

lemma prop47Fiber6Tail_base:prop47Fiber6Tail prop47Fiber6Base=ebasis (6:Fin 33):=by
  ext k
  refine Fin.lastCases ?_ (fun j=>?_) k
  · change prop47Append32 (prop47Fiber6Base.val.val (Fin.last 6)) (Fin.last 32)=0
    exact prop47Append32_last _
  · simp [prop47Fiber6Tail,prop47Append32,prop47Standard7,standard,ebasis,Pi.single_apply,Fin.ext_iff]

lemma prop47NativeJLift_base:prop47NativeJLift prop47Fiber6Base=prop47Standard8:=by
  ext i k
  change prop47Drop32 (prop47JLiftingFrame (prop47Fiber6Tail prop47Fiber6Base) i) k=prop47Standard8.val i k
  rw [prop47Fiber6Tail_base]
  have hframe : prop47JLiftingFrame (ebasis 6) i = ebasis ⟨i.val,by omega⟩ := by
    unfold prop47JLiftingFrame
    by_cases hi : i.val < 6
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      by_cases h6 : i.val = 6
      · rw [ite_eq_left h6]
        congr 1
        exact Fin.ext h6.symm
      · rw [ite_eq_right h6,prop47J_base]
        congr 1
        have hlt := i.isLt
        exact Fin.ext (by change 7 = i.val; omega)
  rw [hframe]
  change prop47Drop32 (ebasis ⟨i.val,by omega⟩) k = (Pi.single (Fin.castLE (show 8≤32 by decide) i) (1:ℝ) : Fin 32→ℝ) k
  simp [prop47Drop32,ebasis,Pi.single_apply,Fin.ext_iff]

#print axioms prop47NativeJLift_continuous
#print axioms prop47NativeJLift_forget
#print axioms prop47NativeJLift_base
end
end MultiplicationBudget.DropUnion
