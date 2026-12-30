import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

/-- The value coordinate is a required lower bound. -/
structure Valid (S : Set (G×ℝ)) : Prop where
  empty : ((0:G),0)∈S
  plus : ∀ {u v : G×ℝ}, u∈S → v∈S → u+v∈S
  safe : ∀ r : ℝ, ((0:G),r)∈S → r≤0

def Filled (S : Set (G×ℝ)) := ∀ x, ∃ c, (x,c)∈S

variable {S T : Set (G×ℝ)} {z : G×ℝ}

theorem Valid.scale (h : Valid S) (hz : z∈S) (n : ℕ) : n • z∈S := by
  induction n with
  | zero => rw [zero_smul];exact h.empty
  | succ n ih => rw [succ_nsmul];exact h.plus ih hz

theorem Valid.pair (h : Valid S) {x : G} {t u : ℝ} (ht : (x,t)∈S)
    (hu : (-x,u)∈S) : t+u≤0 := by
  apply h.safe
  have he := h.plus ht hu
  rwa [Prod.mk_add_mk,add_neg_cancel] at he

theorem maximal (h : Valid S) :
    ∃ T : Set (G×ℝ), S⊆T ∧ Maximal Valid T := by
  apply zorn_subset_nonempty {U : Set (G×ℝ) | Valid U} _ S h
  intro c hc hchain hne
  refine ⟨⋃₀ c,?_,fun U hU => Set.subset_sUnion_of_mem hU⟩
  constructor
  · obtain ⟨U,hU⟩ := hne
    exact Set.mem_sUnion.mpr ⟨U,hU,(show Valid U from hc hU).empty⟩
  · intro u v hu hv
    obtain ⟨A,hA,ha⟩ := Set.mem_sUnion.mp hu
    obtain ⟨B,hB,hb⟩ := Set.mem_sUnion.mp hv
    have hA' : Valid A := hc hA
    have hB' : Valid B := hc hB
    by_cases he : A=B
    · subst A
      exact Set.mem_sUnion.mpr ⟨B,hB,hB'.plus ha hb⟩
    rcases hchain hA hB he with h|h
    · exact Set.mem_sUnion.mpr ⟨B,hB,hB'.plus (h ha) hb⟩
    exact Set.mem_sUnion.mpr ⟨A,hA,hA'.plus ha (h hb)⟩
  intro r hr
  obtain ⟨A,hA,ha⟩ := Set.mem_sUnion.mp hr
  exact (show Valid A from hc hA).safe r ha

end AdditiveCost
end
end KSFinal
