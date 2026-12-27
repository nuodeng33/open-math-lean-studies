import SevenOriginalAnchorJointFailure
import SevenActualFinPrefixJoint
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 600000
attribute [local irreducible] actualFinPrefixJoint actualFinPrefixGood originalPrefixBad37 originalPrefixBadPair

private theorem originalPrefixBad37_mem_tail (n k:ℕ) (γ Δ:ℝ) (z:Fin 37→ℝ) :
    z∈originalPrefixBad37 n k γ Δ ↔
      (fun i:Fin 36=>z i.succ)∉actualFinPrefixGood n k (z 0/22) γ Δ := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin 37=>ℝ) 0
  have h0:(e z).1=z 0:=rfl
  have ht:(e z).2=fun i:Fin 36=>z i.succ := by
    funext i
    change z ((0:Fin 37).succAbove i)=z i.succ
    rw [Fin.zero_succAbove]
  unfold originalPrefixBad37 originalPrefixBadPair
  change (e z).2∉actualFinPrefixGood n k ((e z).1/22) γ Δ ↔ _
  rw [h0,ht]

#print axioms originalPrefixBad37_mem_tail

/-- Only a plain 37→36 coordinate readout is used to pull back the
already verified jointly measurable actual (three parameters,Fin36)
prefix event. This avoids elaborating the nested 36-step type again. -/
theorem originalPrefixBad37_joint_measurable (n k:ℕ) :
    MeasurableSet {p:(ℝ×ℝ)×(Fin 37→ℝ) | p.2∈originalPrefixBad37 n k p.1.1 p.1.2} := by
  let G:((ℝ×ℝ)×(Fin 37→ℝ))→(ℝ×ℝ×ℝ)×(Fin 36→ℝ):=
    fun p=>((p.2 0/22,p.1.1,p.1.2),fun i:Fin 36=>p.2 i.succ)
  have hhead:Measurable (fun p:(ℝ×ℝ)×(Fin 37→ℝ)=>p.2 0/22) :=
    ((measurable_pi_apply 0).comp measurable_snd).div_const _
  have ht:Measurable (fun p:(ℝ×ℝ)×(Fin 37→ℝ)=>fun i:Fin 36=>p.2 i.succ) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i.succ).comp measurable_snd
  have hG:Measurable G:=
    (hhead.prodMk ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))).prodMk ht
  have he:{p:(ℝ×ℝ)×(Fin 37→ℝ) | p.2∈originalPrefixBad37 n k p.1.1 p.1.2}=
    G ⁻¹' (actualFinPrefixJoint n k)ᶜ := by
    ext p
    change p.2∈originalPrefixBad37 n k p.1.1 p.1.2 ↔ ¬ G p∈actualFinPrefixJoint n k
    rw [originalPrefixBad37_mem_tail,actualFinPrefixJoint_mem]
  rw [he]
  exact hG (actualFinPrefixJoint_measurable n k).compl

#print axioms originalPrefixBad37_joint_measurable
end
end ChapterSixVolume
