module

public import StructureCompetition.PencilSelection.Readout

/-!
# Prescribed-prefix and retained-prefix asymptotics

SHARED-READOUT.md §3. These families impose their restrictions
before the Grassmann closure. The two angular densities need not
agree. All statements retain the shared-space obstruction explicitly.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module SharedReadout Real Filter Topology MeasureTheory
open scoped Polynomial
noncomputable section

variable (Q : Pencil) (h : Q.W ∉ grass (programs 6))

def prefixFamily (h : Q.W ∉ grass (programs 6))
    (A : Set (Space Ambient)) (hA : A ⊆ retains Q.P) (ha : extendsThrough Q.old Q.W A) :
    SharedFamily Ambient where
  V := Q.old
  W := Q.W
  A := A
  sub := target_inclusion Q
  frame := complementaryFrame (target_inclusion Q) (target_codimension Q)
  marked := fun _ hS => (hA hS).2
  through := ha
  pos := (six_positive Q h).trans_le (width_antitone_family Q.W 1 (family_exists ha)
    (hA.trans (retains_six Q.P)))

def startFamily (h : Q.W ∉ grass (programs 6)) : SharedFamily Ambient :=
  prefixFamily Q h _ (starts_retains Q.P) (through_start Q)

def retainedFamily (h : Q.W ∉ grass (programs 6)) : SharedFamily Ambient :=
  prefixFamily Q h _ (Set.Subset.refl _) (through_retained Q)

def markedFamily (h : Q.W ∉ grass (programs 6)) (hs : selects Q.P Q.F Q.G) :
    SharedFamily Ambient :=
  prefixFamily Q h _ ((marked_starts Q.P).trans (starts_retains Q.P)) (through_marked Q hs)

theorem starting_limit :
    Tendsto (fun k : ℕ => (k:ℝ) * width Q.W (startsWith Q.P) k) atTop
      (𝓝 ((∫ t in (0:ℝ)..π, density (startFamily Q h) t) / 2)) :=
  universal_limit (startFamily Q h)

theorem retained_limit :
    Tendsto (fun k : ℕ => (k:ℝ) * width Q.W (retains Q.P) k) atTop
      (𝓝 ((∫ t in (0:ℝ)..π, density (retainedFamily Q h) t) / 2)) :=
  universal_limit (retainedFamily Q h)

theorem marked_limit (hs : selects Q.P Q.F Q.G) :
    Tendsto (fun k : ℕ => (k:ℝ) * width Q.W (markedPrograms Q.P) k) atTop
      (𝓝 ((∫ t in (0:ℝ)..π, density (markedFamily Q h hs) t) / 2)) :=
  universal_limit (markedFamily Q h hs)

variable {T : ∀ k : ℕ, Fin k → Space Ambient} {c : ∀ k : ℕ, Fin k → ℝ}

theorem starting_distribution (hT : ∀ k i, T k i ∈ startsWith Q.P)
    (hc : ∀ k i, closest (startFamily Q h).frame (T k i) (c k i))
    (ho : optimalRatio (startFamily Q h) T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop (𝓝 (angularProbability (startFamily Q h))) :=
  actual_distribution (startFamily Q h) hT hc ho

theorem retained_distribution (hT : ∀ k i, T k i ∈ retains Q.P)
    (hc : ∀ k i, closest (retainedFamily Q h).frame (T k i) (c k i))
    (ho : optimalRatio (retainedFamily Q h) T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop
      (𝓝 (angularProbability (retainedFamily Q h))) :=
  actual_distribution (retainedFamily Q h) hT hc ho

theorem marked_distribution (hs : selects Q.P Q.F Q.G)
    (hT : ∀ k i, T k i ∈ markedPrograms Q.P)
    (hc : ∀ k i, closest (markedFamily Q h hs).frame (T k i) (c k i))
    (ho : optimalRatio (markedFamily Q h hs) T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop
      (𝓝 (angularProbability (markedFamily Q h hs))) :=
  actual_distribution (markedFamily Q h hs) hT hc ho

end
end StructureCompetition.PencilSelection
