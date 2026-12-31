import PFStar
import Mathlib.Algebra.Group.Hom.Instances

namespace PFStar
open Equiv
variable {α I M Q : Type} [Finite α] [DecidableEq α] [AddCommGroup M] [AddCommGroup Q]

abbrev Input (I M : Type) := M × (I → M)
abbrev Table (α I M : Type) := Perm α → Input I M

def constant (c : Input I M) : Table α I M := fun _ => c

/-- Pairwise readings for the single divisor, after passing to a quotient.
    The two rows report v+v' and d(v+v')-(β+β'). -/
def adjacent (d : ℤ) (z : α) (x : Table α I M) : Prop :=
  ∀ π i, i ≠ z →
      (∀ u, (x π).2 u + (x (π * swap z i)).2 u = 0) ∧
      (∀ u, d • ((x π).2 u + (x (π * swap z i)).2 u) -
            ((x π).1 + (x (π * swap z i)).1) = 0)

theorem adjacentCriterion [Nonempty I] (d : ℤ) (z : α) (x : Table α I M)
    (f : fixedPair x) :
    adjacent d z x ↔ ∃ c : Input I M, c+c=0 ∧ x=constant c := by
  rw [show (∃ c : Input I M, c+c=0 ∧ x=constant c) ↔
      ∃ c : Input I M, c+c=0 ∧ ∀ π, x π=c by simp [constant,funext_iff]]
  rw [←kernel x z f]
  constructor
  · intro h π i hi
    obtain ⟨v,t⟩ := h π i hi
    obtain ⟨u⟩ := ‹Nonempty I›
    apply Prod.ext
    · change (x π).1 + (x (π * swap z i)).1=0
      simpa only [v u,zsmul_zero,zero_sub,neg_eq_zero] using t u
    exact funext v
  · intro h π i hi
    have p : (x π).1 + (x (π * swap z i)).1=0 := congrArg Prod.fst (h π i hi)
    have v (u : I) : (x π).2 u + (x (π * swap z i)).2 u=0 :=
      congrArg (fun y : Input I M => y.2 u) (h π i hi)
    exact ⟨v,fun u => by rw [v u,zsmul_zero,p,sub_zero]⟩

theorem fullKernel [Nonempty I] (d : ℤ) (z : α)
    (F : Table α I M →+ Q) (x : Table α I M) (f : fixedPair x)
    (detect : F x=0 → adjacent d z x) :
    F x=0 ↔ ∃ c : Input I M, c+c=0 ∧ x=constant c ∧ F (constant c)=0 := by
  constructor
  · intro h
    obtain ⟨c,cc,hc⟩ := (adjacentCriterion d z x f).mp (detect h)
    exact ⟨c,cc,hc,by rw [←hc,h]⟩
  · rintro ⟨c,_,rfl,h⟩
    exact h

theorem missing [Nonempty I] (d : ℤ) (z : α)
    (F : Table α I M →+ Q) (x : Table α I M) (f : fixedPair x)
    (detect : F x=0 → adjacent d z x) (missing : ∃ π, x π=0) :
    F x=0 ↔ x=0 := by
  constructor
  · intro h
    obtain ⟨c,_,hc,_⟩ := (fullKernel d z F x f detect).mp h
    obtain ⟨π,hπ⟩ := missing
    rw [hc] at hπ
    change c=0 at hπ
    rw [hc,hπ]
    rfl
  · intro h
    rw [h,map_zero]

omit [Finite α] [DecidableEq α] in
theorem isolated [Nonempty I] (d : ℤ) (x : Table α I M)
    (v : ∀ π u, (x π).2 u=0)
    (t : ∀ π u, d • (x π).2 u-(x π).1=0) : x=0 := by
  obtain ⟨u⟩ := ‹Nonempty I›
  funext π
  apply Prod.ext
  · change (x π).1=0
    simpa only [v π u,zsmul_zero,zero_sub,neg_eq_zero] using t π u
  exact funext (v π)

end PFStar
