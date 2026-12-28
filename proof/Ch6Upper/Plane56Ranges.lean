module
public import Ch6Upper.Plane56Bridge
public import Ch6Upper.Plane56PosBase
public import Ch6Upper.Plane56NegBase

@[expose] public section

/-! Rational coefficient enclosures on both closed parameter boxes. -/
namespace Ch6Upper.Plane56
open JetWords.LowPlane
open Ch6Upper.Dyadic224
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

structure InChart (z : VecN 55) : Prop where
  positive : 1 / 2 < z 31
  separation : 1 < z 32 - z 40
  pivot : 0 < 2*z 2 + z 0
  size : ∀ i, |z i| < 6

theorem in_range {p : List Int}
    (h31 : 1/2 + delta < midpoint p 31)
    (h32 : 1 + 2*delta < midpoint p 32 - midpoint p 40)
    (h2 : 3 * delta < 2*midpoint p 2 + midpoint p 0)
    (h : ∀ i, |midpoint p i| + delta < 6)
    {z : VecN 55} (hz : closed p z) : InChart z := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith [(abs_le.mp (hz 31)).1]
  · linarith [(abs_le.mp (hz 32)).1,(abs_le.mp (hz 40)).2]
  · linarith [(abs_le.mp (hz 2)).1,(abs_le.mp (hz 0)).1]
  · intro i
    have hm := abs_le.mp (hz i)
    have hb := abs_lt.mp (show |midpoint p i| < 6 - delta by linarith [h i])
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Pos.enclosure {z : VecN 55} (hz : closed Pos.point z) :
    InChart z ∧ 26/100 < z 0 ∧ z 0 < 27/100 ∧ 95/100 < z 1 ∧ z 1 < 96/100 := by
  refine ⟨in_range ?_ ?_ ?_ ?_ hz,?_⟩
  · norm_num [midpoint,Pos.point,listGetInt,U224R,delta]
  · norm_num [midpoint,Pos.point,listGetInt,U224R,delta]
  · norm_num [midpoint,Pos.point,listGetInt,U224R,delta]
  · intro i
    fin_cases i <;> norm_num [midpoint,Pos.point,listGetInt,U224R,delta]
  · have ht := abs_le.mp (hz 0)
    have hu := abs_le.mp (hz 1)
    norm_num [midpoint,Pos.point,listGetInt,U224R,delta] at ht hu
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Neg.enclosure {z : VecN 55} (hz : closed Neg.point z) :
    InChart z ∧ -17/100 < z 0 ∧ z 0 < -16/100 ∧ 17/100 < z 1 ∧ z 1 < 18/100 := by
  refine ⟨in_range ?_ ?_ ?_ ?_ hz,?_⟩
  · norm_num [midpoint,Neg.point,listGetInt,U224R,delta]
  · norm_num [midpoint,Neg.point,listGetInt,U224R,delta]
  · norm_num [midpoint,Neg.point,listGetInt,U224R,delta]
  · intro i
    fin_cases i <;> norm_num [midpoint,Neg.point,listGetInt,U224R,delta]
  · have ht := abs_le.mp (hz 0)
    have hu := abs_le.mp (hz 1)
    norm_num [midpoint,Neg.point,listGetInt,U224R,delta] at ht hu
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem ChartBranch.at_target {p : List Int} {ψ : VecN 55 → VecN 55} {δ : ℝ}
    (b : ChartBranch p ψ δ) {y : Block} (h : ∀ i, |y i| ≤ radius) :
    closed p (ψ (target y)) ∧ chart (ψ (target y)) = target y := by
  have hl : ∀ i, |target y i - center i| < δ :=
    fun i => (target_close y h i).trans_lt b.margin
  exact ⟨b.stays _ hl,(b.solves _ hl).1⟩

theorem Pos.realization {ψ : VecN 55 → VecN 55} {δ : ℝ}
    (b : ChartBranch Pos.point ψ δ) : Solves (ψ ∘ target) ∧
    Positive (fun x => ψ (target x) 0) (fun x => ψ (target x) 1) := by
  refine ⟨?_,⟨?_,inverse_control b.toInverseData 0,inverse_control b.toInverseData 1⟩⟩
  · intro y h
    obtain ⟨hbox,eq⟩ := b.at_target h
    exact ⟨lt_trans (by norm_num) (Pos.enclosure hbox).1.positive,eq⟩
  · intro y h
    exact (Pos.enclosure (b.at_target h).1).2

theorem Neg.realization {ψ : VecN 55 → VecN 55} {δ : ℝ}
    (b : ChartBranch Neg.point ψ δ) : Solves (ψ ∘ target) ∧
    Negative (fun x => ψ (target x) 0) (fun x => ψ (target x) 1) := by
  refine ⟨?_,⟨?_,inverse_control b.toInverseData 0,inverse_control b.toInverseData 1⟩⟩
  · intro y h
    obtain ⟨hbox,eq⟩ := b.at_target h
    exact ⟨lt_trans (by norm_num) (Neg.enclosure hbox).1.positive,eq⟩
  · intro y h
    exact (Neg.enclosure (b.at_target h).1).2

#print axioms Pos.enclosure
#print axioms Neg.enclosure
#print axioms Pos.realization
#print axioms Neg.realization
end
end Ch6Upper.Plane56
