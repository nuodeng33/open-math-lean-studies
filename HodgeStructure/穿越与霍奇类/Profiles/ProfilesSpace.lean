import StructureCompetition.StableCore.CoreEquivalence
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Connected.TotallyDisconnected

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U]
variable {S : U → Set I} {u : U} {z : I → ℝ}

def legal (A : Set I) (z : I → ℝ) : Prop := ∀ i, i ∉ A → z i = 0
def live (A : Set I) (z : I → ℝ) : Prop := ∀ i ∈ A, z i ≠ 0
def full (S : U → Set I) (u : U) : Prop := ∀ v, S u ⊆ S v → S v ⊆ S u

def Data (S : U → Set I) := {p : U × (I → ℝ) // legal (S p.1) p.2}
instance : TopologicalSpace (Data S) := by unfold Data; infer_instance

def out (S : U → Set I) (p : Data S) : I → ℝ := p.val.2
def state (p : Data S) : U := p.val.1

theorem out_cont (S : U → Set I) : Continuous (out S) :=
  continuous_subtypeVal.snd

theorem state_cont (S : U → Set I) : Continuous (state (S:=S)) :=
  continuous_subtypeVal.fst

end Profiles
