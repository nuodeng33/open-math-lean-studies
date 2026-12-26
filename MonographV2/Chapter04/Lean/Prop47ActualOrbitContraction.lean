import DropUnion.FramePublicAPI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- The fixed standard eight-plane, used at the basepoint e7 of DropSphere24. -/
def Prop47Plane8Supported (F:Fin 8→E32) : Prop :=
  ∀ i:Fin 8,∀ k:Fin 33,8≤k.val→F i k=0

def prop47OrbitTarget (i:Fin 8):E32 := ebasis ⟨i.val+8,by omega⟩

def prop47OrbitContraction (t:ℝ) (F:Fin 8→E32):Fin 8→E32 := fun i=>
  Real.cos (Real.pi*t/2) • F i + Real.sin (Real.pi*t/2) • prop47OrbitTarget i

lemma prop47OrbitTarget_frame : IsFrame8 prop47OrbitTarget := by
  intro i j
  unfold prop47OrbitTarget
  rw [dot33_ebasis_left]
  by_cases h:i=j
  · subst j;simp [ebasis]
  · have hne:(⟨i.val+8,by omega⟩:Fin 33)≠⟨j.val+8,by omega⟩:=by
      intro he
      apply h;apply Fin.ext
      have hh := congrArg (fun k : Fin 33=>k.val) he
      change i.val+8=j.val+8 at hh
      omega
    simp [ebasis,h,hne]

theorem prop47OrbitContraction_continuous :
    Continuous (fun z:ℝ×(Fin 8→E32)=>prop47OrbitContraction z.1 z.2) := by
  refine continuous_pi fun i=>?_
  exact ((Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const 2)).smul
      ((continuous_apply i).comp continuous_snd)).add
    ((Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const 2)).smul continuous_const)

theorem prop47OrbitContraction_valid (F:Fin 8→E32) (hF:IsFrame8 F)
    (hs:Prop47Plane8Supported F) (t:ℝ):IsFrame8Pi31 (prop47OrbitContraction t F) := by
  have ho (i j:Fin 8):dot33 (F i) (prop47OrbitTarget j)=0:=by
    unfold prop47OrbitTarget
    rw [dot33_ebasis_right]
    exact hs i _ (by dsimp;omega)
  have ho' (i j:Fin 8):dot33 (prop47OrbitTarget i) (F j)=0:=by rw [dot33_comm];exact ho j i
  refine ⟨?_,?_⟩
  · intro i j
    unfold prop47OrbitContraction
    simp only [dot33_add_left,dot33_add_right,dot33_smul_left,dot33_smul_right,
      hF i j,prop47OrbitTarget_frame i j,ho i j,ho' i j,mul_zero,zero_add,add_zero]
    by_cases hij:i=j
    · simp only [hij,ite_true,mul_one]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t/2)]
    · simp [hij]
  · intro i
    unfold prop47OrbitContraction inPi31 prop47OrbitTarget
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hs i _ (by decide : 8≤(Fin.last 32).val)]
    have hne:(32:Fin 33)≠(⟨i.val+8,by omega⟩:Fin 33):=by
      intro he
      have hh := congrArg (fun k:Fin 33=>k.val) he
      change 32=i.val+8 at hh
      omega
    simp [ebasis,hne]

theorem prop47OrbitContraction_zero (F:Fin 8→E32):prop47OrbitContraction 0 F=F:=by
  ext i k;simp [prop47OrbitContraction]

theorem prop47OrbitContraction_one (F:Fin 8→E32):
    prop47OrbitContraction 1 F=prop47OrbitTarget:=by
  ext i k
  simp [prop47OrbitContraction,Real.cos_pi_div_two,Real.sin_pi_div_two]

#print axioms prop47OrbitContraction_valid
#print axioms prop47OrbitContraction_continuous
end
end MultiplicationBudget.DropUnion
