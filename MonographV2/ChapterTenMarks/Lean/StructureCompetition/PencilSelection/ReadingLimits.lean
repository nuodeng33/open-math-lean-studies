module

public import StructureCompetition.PencilSelection.ReadingState

/-!
# A nonsingular sample matrix persists under coefficient limits

ONE-DIRECTION-SHARED.md §3. The continuity argument uses the original
evaluation matrix directly, with the fixed ten samples and no choices
of roots of a perturbed eliminant.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def shiftedReadings (t : ℝ) (s : ReadingState) : ReadingState :=
  (s.1,s.2.1,(fun i => 1*s.2.2.1 i+t*s.2.2.2 i),s.2.2.2)

def matrixOfReadings (s : ReadingState) :=
  readingMatrix (readGauge s.1 s.2.1) (readTrace s.2.2.1) (readTrace s.2.2.2)

theorem continuous_matrixOfReadings : Continuous matrixOfReadings := by
  refine continuous_matrix fun i j => ?_
  have ht : Continuous (shiftedReadings (sampleAt i.val)) := by unfold shiftedReadings;fun_prop
  simp only [matrixOfReadings,readingMatrix,Matrix.of_apply,sampleCell]
  split
  · exact (continuous_firstTest.comp ht).mul continuous_const
  exact (continuous_lastTest.comp ht).mul continuous_const

variable {P : Prefix} {B : ℕ → Data} {r : ℕ → Observers} {l : Observers}
  {p q : ℕ → ℝ[X]} {f g : ℝ[X]}

theorem AlongScans.measures (h : AlongScans P B r l) (hp : CoeffLimit p f) :
    Tendsto (fun n => measures (r n) (p n)) atTop (𝓝 (measures l f)) :=
  tendsto_pi_nhds.mpr fun i => h.row i hp

theorem AlongScans.state (h : AlongScans P B r l) (hp : CoeffLimit p f) (hq : CoeffLimit q g) :
    Tendsto (fun n => stateOf P (B n) (r n) (p n) (q n))
      atTop (𝓝 (stateOf P (reference P) l f g)) :=
  (h.measures (h.near.octic.mul h.near.line)).prodMk_nhds
    ((h.measures (h.near.line.mul h.near.line)).prodMk_nhds
      ((h.measures hp).prodMk_nhds (h.measures hq)))

theorem firstTest_state (P : Prefix) (D : Data) (l : Observers) (p q : ℝ[X]) :
    firstTest (stateOf P D l p q) = obstruction (observingGauge P D l).toGauge
      (observe l p).toTrace := rfl

theorem lastTest_state (P : Prefix) (D : Data) (l : Observers) (p q : ℝ[X]) :
    lastTest (stateOf P D l p q) = cubicTest (observingGauge P D l) (observe l p) := rfl

theorem sample_state (P : Prefix) (D : Data) (l : Observers) (p q : ℝ[X]) :
    matrixOfReadings (stateOf P D l p q) =
      readingMatrix (observingGauge P D l) (observe l p) (observe l q) := rfl

theorem AlongScans.persist (h : AlongScans P B r l) (hp : CoeffLimit p f) (hq : CoeffLimit q g)
    (ht : DistinctReadings (observingGauge P (reference P) l) (observe l f) (observe l g)) :
    ∀ᶠ n in atTop, DistinctReadings (observingGauge P (B n) (r n))
      (observe (r n) (p n)) (observe (r n) (q n)) := by
  have h₁ := (continuous_firstTest.tendsto _).comp (h.state hq hq)
  have h₂ := (continuous_matrixOfReadings.matrix_det.tendsto _).comp (h.state hp hq)
  simp only [Function.comp_def,firstTest_state,sample_state] at h₁ h₂
  filter_upwards [h₁.eventually_ne ht.atInfinity,h₂.eventually_ne ht.invertible] with n h₁ h₂
  exact ⟨h₁,h₂⟩

theorem AlongScans.pass (h : AlongScans P B r l) (hp : CoeffLimit p f)
    (hm : ∀ᶠ n in atTop, oneProduct (B n).v (p n)) :
    (observe l f).pass (observingGauge P (reference P) l) := by
  have he := (h.moving.and hm).mono fun _ ht => ht.1.pass ht.2
  have h₁ := (continuous_firstTest.tendsto _).comp (h.state hp hp)
  have h₂ := (continuous_lastTest.tendsto _).comp (h.state hp hp)
  simp only [Function.comp_def,firstTest_state,lastTest_state] at h₁ h₂
  exact ⟨tendsto_nhds_unique_of_eventuallyEq h₁ tendsto_const_nhds
    (he.mono fun _ h => h.1),tendsto_nhds_unique_of_eventuallyEq h₂ tendsto_const_nhds
    (he.mono fun _ h => h.2)⟩

end
end StructureCompetition.PencilSelection
