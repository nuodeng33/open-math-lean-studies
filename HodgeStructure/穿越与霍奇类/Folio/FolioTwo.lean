import FolioCore
namespace Folio
open Finset

def two : Finset Bool := {false,true}

structure Row where
  n : ℚ
  x : ℚ
  y : ℚ
  a : ℚ
  b : ℚ

def Row.charge (r : Row) (j : Bool) := if j then r.b else r.a

def Row.coeff (r : Row) (U : Finset Bool) :=
  if false ∈ U then (if true ∈ U then (0:ℚ) else r.x)
  else (if true ∈ U then r.y else r.n)

def Row.good (r : Row) :=
  Whole r.n ∧ Whole (r.x+r.a*r.n) ∧ Whole (r.y+r.b*r.n) ∧
    Whole (r.a*r.b*r.n+r.b*r.x+r.a*r.y)

theorem test0 {P : Finset Bool → ℚ} {f : Bool → ℚ} :
    valid ∅ f P ↔ Whole (P ∅) := by
  constructor
  · intro h
    rw [←twist_empty f P]; exact h _ (subset_refl _)
  · intro h U sub
    have he := subset_empty.mp sub
    rwa [he,twist_empty]

theorem two_good (r : Row) (h : r.good) : valid two r.charge r.coeff := by
  have fi : false ∉ ({true} : Finset Bool) := by simp
  have tr : true ∉ (∅ : Finset Bool) := notMem_empty _
  rw [two,restrict _ _ fi,show ({true} : Finset Bool) = insert true ∅ from rfl,restrict _ _ tr,restrict _ _ tr,
    test0,test0,test0,test0]
  rcases h with ⟨a,b,c,d⟩
  simp [upper, Row.coeff, Row.charge]
  exact ⟨⟨a,c⟩,b, by convert d using 1;ring⟩

end Folio
