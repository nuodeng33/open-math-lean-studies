import SevenAnchorNull
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- The actual two distinct coordinate readouts from the full independent
coefficient cube have precisely the two-coordinate product law. -/
theorem cubeLaw_pair_preserving (n:ℕ) (a b:Fin (n+1)) (hne:b≠a) :
    MeasurePreserving (fun x:Fin (n+1)→ℝ=>(x a,x b)) (cubeLaw (Fin (n+1)))
      (unitLaw.prod unitLaw) := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne
  let ν : Fin (n+1)→Measure ℝ := fun _=>unitLaw
  have hp := measurePreserving_piFinSuccAbove ν a
  have hq : MeasurePreserving (Function.eval j : (Fin n→ℝ)→ℝ)
      (Measure.pi (fun _ : Fin n=>unitLaw)) unitLaw :=
    measurePreserving_eval (fun _ : Fin n=>unitLaw) j
  have hp' : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) a) (cubeLaw (Fin (n+1)))
        (unitLaw.prod (cubeLaw (Fin n))) := by simpa only [ν,cubeLaw] using hp
  have hprod : MeasurePreserving (fun p:ℝ×(Fin n→ℝ)=>(p.1,p.2 j))
      (unitLaw.prod (cubeLaw (Fin n))) (unitLaw.prod unitLaw) :=
    (MeasurePreserving.id unitLaw).prod hq
  have ht := hprod.comp hp' 
  convert ht using 1
  funext x
  change (x a,x b)=(x a,x (a.succAbove j))
  rw [hj]

/-- Every actual weighted-power equality between distinct normalized cube
coordinates is null under the complete product law. -/
theorem cubeLaw_pair_powerTie_null (n:ℕ) (a b:Fin (n+1)) (hne:b≠a)
    (p q:ℕ) (hq:0<q) :
    cubeLaw (Fin (n+1)) {x | |x a|^p=|x b|^q}=0 := by
  have hp:=cubeLaw_pair_preserving n a b hne
  have hmeas : MeasurableSet (anchorTie p q) := by
    unfold anchorTie
    apply measurableSet_eq_fun <;> fun_prop
  change cubeLaw (Fin (n+1)) ((fun x:Fin (n+1)→ℝ=>(x a,x b)) ⁻¹' anchorTie p q)=0
  rw [←Measure.map_apply hp.measurable hmeas,hp.map_eq]
  exact anchorTie_null p q hq

def originalWeightedRadius {n:ℕ} (w:Fin (n+1)→ℕ) (y:Fin (n+1)→ℝ) (i:Fin (n+1)) : ℝ :=
  |y i|^((w i:ℝ)⁻¹)

theorem originalWeightedRadius_pow {n:ℕ} (w:Fin (n+1)→ℕ)
    (y:Fin (n+1)→ℝ) (i:Fin (n+1)) (hi:0<w i) :
    (originalWeightedRadius w y i)^w i=|y i| := by
  unfold originalWeightedRadius
  rw [←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _),
    inv_mul_cancel₀ (by exact_mod_cast hi.ne'),Real.rpow_one]

/-- Unique weighted maximizing coordinates fail only on a finite union of
null pairwise ties. The reduction uses actual integer powers. -/
theorem cubeLaw_weightedTie_null {n:ℕ} (w:Fin (n+1)→ℕ) (hw:∀ i,0<w i) :
    cubeLaw (Fin (n+1)) {y | ∃ a b, b≠a ∧ originalWeightedRadius w y a=originalWeightedRadius w y b}=0 := by
  let S : Fin (n+1)→Fin (n+1)→Set (Fin (n+1)→ℝ) :=
    fun a b=>if b≠a then {y | |y a|^(w b)=|y b|^(w a)} else ∅
  have hS:∀ a b,cubeLaw (Fin (n+1)) (S a b)=0 := by
    intro a b
    unfold S
    split
    · rename_i h
      exact cubeLaw_pair_powerTie_null n a b h (w b) (w a) (hw a)
    · exact measure_empty
  have hnull : cubeLaw (Fin (n+1)) (⋃ a,⋃ b,S a b)=0 :=
    measure_iUnion_null (fun a=>measure_iUnion_null (hS a))
  apply le_antisymm _ bot_le
  change _≤(0:ℝ≥0∞)
  rw [←hnull]
  apply measure_mono
  rintro y ⟨a,b,hne,he⟩
  apply mem_iUnion.mpr
  refine ⟨a,mem_iUnion.mpr ⟨b,?_⟩⟩
  unfold S
  rw [ite_eq_left hne]
  change |y a| ^ w b = |y b| ^ w a
  rw [←originalWeightedRadius_pow w y a (hw a),←originalWeightedRadius_pow w y b (hw b),he,
    ←pow_mul,←pow_mul,mul_comm (w a) (w b)]

#print axioms cubeLaw_pair_preserving
#print axioms cubeLaw_pair_powerTie_null
#print axioms cubeLaw_weightedTie_null
end
end ChapterSixVolume
