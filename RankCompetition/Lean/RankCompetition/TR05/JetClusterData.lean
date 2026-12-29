module

public import RankCompetition.TR05.JetCircuitLift

/-!
A primary row receives all interactions between distinct blocks. Internal shifts can go to independent secondary rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
structure Plan (I T : Type) where
  src : T → I
  n : T → ℕ
  f : Equiv.Perm I
  finalRow : T → I

namespace Plan
variable (D : Plan I T) [Fintype T]

def own (i : I) := univ.filter fun t => D.src t=i
def first (i : I) := univ.filter fun t => D.f (D.src t)=i
def last (i : I) := univ.filter fun t => D.finalRow t=i ∧ 1<D.n t
def used (i : I) := D.own i ∪ D.first i ∪ D.last i
def size (i : I) := ∑ t ∈ D.own i, D.n t
def prior (i : I) := ∑ t ∈ D.first i, D.n t
def width (i : I) := ∑ t ∈ D.last i, D.n t
def forward (i : I) := ∑ t ∈ D.first i, (D.prior i-D.n t)*D.n t
def inward (i : I) := ∑ t ∈ D.last i, (D.n t-1)^2

structure Ready (a b r : ℕ) : Prop where
  pos : ∀ t, 0 < D.n t
  total : (∑ t, D.n t) = r
  fewer : Fintype.card T < r
  diff : ∀ i, D.f i ≠ i
  miss : ∀ t, 1<D.n t → D.finalRow t ≠ D.src t
  apart : ∀ t, 1<D.n t → D.finalRow t ≠ D.f (D.src t)
  fit : ∀ i, D.size i ≤ a
  room : ∀ i, D.size i + D.prior i ≤ b
  cross : ∀ i, ∀ t ∈ D.first i, D.prior i + 1 ≤ a-D.size i+D.n t
  inside : ∀ i, D.width i ≤ a-D.size i
  side : ∀ i, ∀ t ∈ D.last i, D.n t + D.prior i + D.size i ≤ b
  space : ∀ i, r - D.size i + D.forward i + D.inward i ≤ (a-D.size i)*(b-D.size i)

theorem own_iff (i : I) (t : T) : t∈D.own i ↔ D.src t=i := by simp [own]
theorem first_iff (i : I) (t : T) : t∈D.first i ↔ D.f (D.src t)=i := by simp [first]
theorem last_iff (i : I) (t : T) : t∈D.last i ↔ D.finalRow t=i ∧ 1<D.n t := by simp [last]

variable {D} (h : D.Ready a b r)
include h

theorem Ready.separate₀ (i : I) : Disjoint (D.own i) (D.first i) := by
  simp only [disjoint_left,own_iff,first_iff]
  exact fun t he hf => h.diff i (by rw [he] at hf;exact hf)

theorem Ready.separate₁ (i : I) : Disjoint (D.own i ∪ D.first i) (D.last i) := by
  simp only [disjoint_left,mem_union,own_iff,first_iff,last_iff]
  rintro t (he|he) ⟨ht,hp⟩
  · exact h.miss t hp (ht.trans he.symm)
  exact h.apart t hp (ht.trans he.symm)

end Plan

end Cluster

end RankCompetition.TR05.Jet
