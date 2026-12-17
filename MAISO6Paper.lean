module

public import MAISO6Relabel
public import MAISO6Cut
public import MAISO6Slice

@[expose] public section

/-! All numbered claims of *Noncancelling mixed-frequency minimizers
for modular addition*. Statement uses the actual parameters, physical
Lebesgue measure, and all exact fits including singular and boundary fits. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory
variable {p H : ℕ} [NeZero p]

theorem theorem_one (hp : 5 ≤ p) (ho : Odd p) (hH : p^3 ≤ H) :
    ∃ w : Params (Fin H) p, output w = target ∧ √(normSq w) < radius p ∧
      (∀ j, active w j ∧ ¬singleFrequency w j) ∧ distinctRays w ∧ noncancelling w ∧
      Function.Surjective (fderiv ℝ output w) ∧
      unitMultiplicity volume w ((p:ℝ)^3/2) ∧
      learningCoefficient volume w = (p:ℝ)^3/2 ∧
      ∀ v : Params (Fin H) p, output v = target →
        learningCoefficient volume w ≤ learningCoefficient volume v := by
  letI := params_haar (J:=Fin H) (p:=p)
  have hh : p^2 ≤ H := (Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 2 ≤ 3)).trans hH
  obtain ⟨w,he,hi,hj,hr,hn,hs⟩ := paper_small_width hp ho hh
  have hm := regular_lebesgue he hs
  have hml : powerLog volume w ((p:ℝ)^3/2) 0 := by
    simpa only [powerLog_zero] using hm
  have hl := coefficient_of_powerLog (x:=w) (a:=(p:ℝ)^3/2) (m:=0)
    (volume : Measure (Params (Fin H) p)) hml
  refine ⟨w,he,hi,hj,hr,hn,hs,hm,hl,?_⟩
  intro v hv
  rw [hl]
  exact all_fits_lower (volume : Measure (Params (Fin H) p)) (by simpa using hH) hv

def fourierForced (p H : ℕ) [NeZero p] :=
  ∀ w : Params (Fin H) p, output w = target → √(normSq w) ≤ radius p →
    (∀ v : Params (Fin H) p, output v = target → √(normSq v) ≤ radius p →
      learningCoefficient volume w ≤ learningCoefficient volume v) →
    ∀ j, active w j → singleFrequency w j

theorem not_fourierForced (hp : 5 ≤ p) (ho : Odd p) (hH : p^3 ≤ H) :
    ¬ fourierForced p H := by
  intro h
  obtain ⟨w,he,hi,hj,_,_,_,_,_,hm⟩ := theorem_one hp ho hH
  have hp' : 0 < H := (pow_pos (by omega : 0 < p) 3).trans_le hH
  let j : Fin H := ⟨0,hp'⟩
  exact (hj j).2 (h w he hi.le (fun v hv _ => hm v hv) j (hj j).1)

#check theorem_one
#check paper_small_width
#check all_fits_lower
#check coefficient_of_powerLog
#check learningCoefficient_cut
#check lemma_two
#check singular_bounds
#check not_fourierForced
#print axioms theorem_one
#print axioms paper_small_width
#print axioms all_fits_lower
#print axioms coefficient_of_powerLog
#print axioms learningCoefficient_cut
#print axioms lemma_two
#print axioms singular_bounds
#print axioms not_fourierForced
end
end MAIS.O6
