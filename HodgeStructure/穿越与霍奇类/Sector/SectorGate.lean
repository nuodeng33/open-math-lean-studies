import SectorExact
import ProfilesBarrier

open Profiles
open scoped Classical
noncomputable section
namespace Sector

variable {n : ℕ} {U : Type} {S : U → Set (Fin n)} {phase fee : U → ℕ}

def allowed (S : U → Set (Fin n)) (fee : U → ℕ) (M : ℕ) (u : U) : Set (Fin n) :=
  {a | a ∈ S u ∧ fee u ≤ M}

theorem screen [Nonempty U] (hn : n=8 ∨ n=9) (h : compatible S phase)
    (lo : ∀ u, ∀ a ∈ S u, price a ≤ fee u)
    (hi : ∀ a, ∃ u, a ∈ S u ∧ fee u = price a)
    (j M : ℕ) :
    served (allowed S fee M) j ↔ n ≤ j ∧ 2*p n ≤ M := by
  constructor
  · intro h0
    constructor
    · by_contra! h1
      apply simultaneous (j:=j) (S:=S) (miss hn h h1)
      obtain ⟨T,w,e⟩ := h0
      refine ⟨T,w,?_⟩
      intro a
      obtain ⟨u,t,b,_⟩ := e a
      exact ⟨u,t,b⟩
    · apply (cap hn M).mp
      intro a _
      obtain ⟨T,_,e⟩ := h0
      obtain ⟨u,_,b,t⟩ := e a
      exact (lo u a b).trans t
  · rintro ⟨w,m⟩
    obtain ⟨T,t,_,bound,e⟩ := (resources hn h lo hi j (bill n) M).mpr ⟨w,le_rfl,m⟩
    refine ⟨T,t,?_⟩
    intro a
    obtain ⟨u,r,b⟩ := e a (Finset.mem_univ _)
    exact ⟨u,r,b,bound u r⟩

def err (n M j : ℕ) : ℝ := if n ≤ j ∧ 2*p n ≤ M then 0 else 1

theorem exactCost [Nonempty U] (hn : n=8 ∨ n=9) (h : compatible S phase)
    (lo : ∀ u, ∀ a ∈ S u, price a ≤ fee u)
    (hi : ∀ a, ∃ u, a ∈ S u ∧ fee u = price a)
    (M j : ℕ) : cost (allowed S fee M) j = err n M j := by
  unfold cost err
  simp only [screen hn h lo hi]

end Sector
