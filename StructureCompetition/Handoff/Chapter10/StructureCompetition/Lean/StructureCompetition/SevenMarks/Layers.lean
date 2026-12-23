module

public import StructureCompetition.SevenMarks.BottomIdentity

/-!
# Counting markings over one real projective position

SEVEN-MARK-BOUND-CHECK.md §1. Work with arbitrary finite subsets so
no finiteness hypothesis is needed in the tangent-kernel count.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

def layer (S : Finset Marking) (p : Option ℝ) := S.filter (fun m => m.1 = p)

def Curve.listed (y : Curve) (S : Finset Marking) :=
  ∃ U, y.controlled U ∧ (S:Set Marking) ⊆ U

variable {S : Finset Marking} {p : Option ℝ} {y : Curve} {t : ℝ} {m : Marking}

theorem Curve.listed.member (hs : y.listed S) (hm : m ∈ layer S p) :
    y.accepts p m.2 := by
  obtain ⟨U,hU,hS⟩ := hs
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
  rw [← he]
  exact hU.1 (hS hx)

theorem Curve.listed.atPoint (hs : y.listed S) (hm : m ∈ layer S (some t)) :
    y.atRow t = Q y.axes m.2 ∧ oriented m.2 :=
  hs.member hm

theorem Curve.listed.infty (hs : y.listed S) : (layer S none).card ≤ 1 := by
  obtain ⟨U,hU,hS⟩ := hs
  apply Finset.card_le_one.mpr
  intro m hm n hn
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
  obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hn
  refine Prod.ext (he.trans hf.symm) (Curve.infinity_unique hU ?_ ?_)
  · rw [← he]
    exact hS hx
  rw [← hf]
  exact hS hy

theorem Curve.listed.zero (hs : y.listed S) (hp : y.atRow t 0 = 0)
    (hm : m ∈ layer S (some t)) :
    0 < m.2.b ∧ chi y.axes (y.atRow t) ≠ 0 := by
  obtain ⟨U,hU,hS⟩ := hs
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
  have hh : (some t,m.2) ∈ U := by rw [← he];exact hS hx
  exact ⟨Curve.zero_positive hU hh hp,Curve.chi_nonzero hU hh hp⟩

theorem Curve.listed.zero_bound (hs : y.listed S) (hp : y.atRow t 0 = 0) :
    (layer S (some t)).card ≤ 2 := by
  refine le_trans ?_ ((chi y.axes (y.atRow t)).roots.toFinset_card_le.trans
    ((card_roots' _).trans (chi_degree _ _)))
  apply Finset.card_le_card_of_injOn (fun m => m.2.b^2)
  · intro m hm
    exact Multiset.mem_toFinset.mpr
      ((mem_roots (hs.zero hp hm).2).mpr (chi_root (hs.atPoint hm).1))
  intro m hm n hn he
  have h₁ := (hs.atPoint hm).1
  have h₂ := (hs.atPoint hn).1
  have b := (hs.zero hp hm).1
  have c := (hs.zero hp hn).1
  have e := (sq_eq_sq₀ b.le c.le).mp he
  refine Prod.ext ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm) ?_
  exact (recover_bottom h₁ (first_zero hp h₁) b).symm.trans
    ((congrArg (rebuild y.axes (y.atRow t)) e).trans (recover_bottom h₂ (first_zero hp h₂) c))

theorem Curve.listed.positive_bound (h : y.valid) (hs : y.listed S)
    (hp : 0 < y.atRow t 0) : (layer S (some t)).card ≤ 2 := by
  refine le_trans ?_ (show (Finset.univ : Finset Bool).card ≤ 2 by decide)
  apply Finset.card_le_card_of_injOn (fun m => decide (0 ≤ m.2.b))
  · intro m _
    exact Finset.mem_univ _
  intro m hm n hn he
  have h₁ := hs.atPoint hm
  have h₂ := hs.atPoint hn
  refine Prod.ext ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm) ?_
  exact positive_sign h.1 hp h₁.1 h₁.2 h₂.1 h₂.2 (by simpa using he)

end
end StructureCompetition.SevenMarks
