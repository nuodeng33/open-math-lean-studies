import SevenPrefixCoordinates
import SevenMixedPrefixLaw
import Mathlib.MeasureTheory.Constructions.Pi
open Set MeasureTheory
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- Canonical measurable equivalence from the ordered nested prefix to
the original finite coordinate product; append is the final Fin slot. -/
def descEquiv : (n:ℕ)→DescPrefix n ≃ᵐ (Fin n→ℝ)
  | 0 => by
    change PUnit ≃ᵐ (Fin 0→ℝ)
    exact MeasurableEquiv.ofUniqueOfUnique _ _
  | n+1 =>
    ((MeasurableEquiv.prodCongr (descEquiv n) (MeasurableEquiv.refl ℝ)).trans
      (MeasurableEquiv.prodComm : (Fin n→ℝ)×ℝ ≃ᵐ ℝ×(Fin n→ℝ))).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)).symm

private theorem descEquiv_snoc (n:ℕ) (x:DescPrefix (n+1)) :
    descEquiv (n+1) x = Fin.snoc (descEquiv n x.1) x.2 := by
  change Fin.insertNthEquiv (fun _ : Fin (n+1) => ℝ) (Fin.last n) (x.2,descEquiv n x.1) = _
  rw [Fin.insertNthEquiv_last,Fin.snocEquiv_apply]

theorem descEquiv_read (n:ℕ) (x:DescPrefix n) (i:Fin n) :
    descEquiv n x i = descGet n x i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [descEquiv_snoc]
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [descGet]
    · simp only [Fin.snoc_castSucc,Fin.val_castSucc,descGet,ite_eq_right (Nat.ne_of_lt j.isLt)]
      exact ih x.1 j

/-- Actual iterated Fubini prefix law is exactly the original independent
product of coordinate laws, including the single fair-sign anchor. -/
theorem descEquiv_measurePreserving (ν:ℕ→Measure ℝ) [∀ n, SigmaFinite (ν n)]
    (hν:∀ n,ν n univ=1) (n:ℕ) :
    MeasurePreserving (descEquiv n) (descPrefixLaw ν n) (Measure.pi (fun i:Fin n=>ν i.val)) := by
  induction n with
  | zero =>
    refine ⟨(descEquiv 0).measurable,?_⟩
    change Measure.map (descEquiv 0) (Measure.dirac (PUnit.unit : DescPrefix 0)) = _
    rw [Measure.pi_of_empty _ (descEquiv 0 PUnit.unit)]
    exact Measure.map_dirac' (descEquiv 0).measurable (PUnit.unit : DescPrefix 0)
  | succ n ih =>
    let _ : IsFiniteMeasure (descPrefixLaw ν n) := ⟨by rw [descPrefixLaw_univ ν hν]; simp⟩
    have hp := MeasurePreserving.prod ih (MeasurePreserving.id (ν n))
    have hs : MeasurePreserving (Prod.swap : (Fin n→ℝ)×ℝ→ℝ×(Fin n→ℝ))
        ((Measure.pi (fun i:Fin n=>ν i.val)).prod (ν n))
        ((ν n).prod (Measure.pi (fun i:Fin n=>ν i.val))) := Measure.measurePreserving_swap
    have hsplit := measurePreserving_piFinSuccAbove (fun i:Fin (n+1)=>ν i.val) (Fin.last n)
    have hsplit' : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)).symm
        ((ν n).prod (Measure.pi (fun i:Fin n=>ν i.val)))
        (Measure.pi (fun i:Fin (n+1)=>ν i.val)) := by
      simpa only [Fin.val_last,Fin.succAbove_last,Fin.val_castSucc] using
        MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) (Fin.last n)) hsplit
    exact (hp.trans hs).trans hsplit'

#print axioms descEquiv_read
#print axioms descEquiv_measurePreserving
end
end ChapterSixVolume
