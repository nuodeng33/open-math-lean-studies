module

public import StructureCompetition.PencilSelection.UniqueRules

/-!
# Continuous polynomial tests on a pair of readouts

ONE-DIRECTION-SHARED.md §3. A state records the mixed product, the
quartic square and the two candidate outputs. Keep the operands out
of the state space so they cannot enter a compactness hypothesis.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev ReadingList := Channel → ℝ
abbrev ReadingState := ReadingList × ReadingList × ReadingList × ReadingList

def readTrace (a : ReadingList) : FullTrace ℝ :=
  ⟨⟨a .rm,a .ra,a .rb,a .rc,a .rd,a .rp,a .ri,a .rj,a .rx,a .ry⟩,a .rz⟩

def readGauge (w k : ReadingList) : FullGauge ℝ :=
  ⟨⟨w .rp,w .ri,w .rj,w .rx,w .ry,k .rx,k .ry⟩,w .rz,k .rz⟩

def measures (l : Observers) (f : ℝ[X]) : ReadingList := fun i => l i f

def stateOf (P : Prefix) (D : Data) (r : Observers) (p q : ℝ[X]) : ReadingState :=
  (measures r (D.h*D.fourth P),measures r (D.fourth P*D.fourth P),measures r p,measures r q)

def firstTest (s : ReadingState) :=
  obstruction (readGauge s.1 s.2.1).toGauge (readTrace s.2.2.1).toTrace

def lastTest (s : ReadingState) := cubicTest (readGauge s.1 s.2.1) (readTrace s.2.2.1)

set_option maxHeartbeats 800000 in
theorem continuous_firstTest : Continuous firstTest := by
  unfold firstTest
  simp only [obstruction,eliminate,side,readGauge,readTrace]
  fun_prop

set_option maxHeartbeats 800000 in
theorem continuous_lastTest : Continuous lastTest := by
  unfold lastTest
  simp only [cubicTest,threeSides,lastSide,side,readGauge,readTrace]
  fun_prop

end
end StructureCompetition.PencilSelection
