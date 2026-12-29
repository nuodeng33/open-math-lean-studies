module

public import LogRank.FibreIntegrate

/-! A coordinate is usable if every subset of its alphabet is at least half covered by the projection of one color class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable (C : (Fin q → X) → J)

def Projects (i : Fin q) (c : J) (x : X) := ∃ p, p i = x ∧ C p = c

def Good (i : Fin q) :=
  ∀ A : Finset X, ∃ c, A.card ≤ 2*(A.filter (Projects C i c)).card

def blocked := univ.filter fun i => ¬ Good C i

def factor (i : Fin q) := if i ∈ blocked C then (2:ℕ) else 1

theorem product_factor : ∏ i, factor C i = 2^(blocked C).card := by
  unfold factor
  rw [← prod_filter,show univ.filter (fun i => i ∈ blocked C) = blocked C by ext;simp,
      prod_const]

variable [Nonempty X]

theorem witness (i : Fin q) :
    ∃ A : Finset X, A.Nonempty ∧ ∀ c, factor C i * (A.filter (Projects C i c)).card ≤ A.card := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_cases hi : Good C i
  · refine ⟨{x},singleton_nonempty _,fun c => ?_⟩
    simpa [factor,blocked,hi] using card_filter_le ({x} : Finset X) (Projects C i c)
  have hh := hi
  unfold Good at hh
  push Not at hh
  obtain ⟨A,hA⟩ := hh
  refine ⟨A,card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hA (C fun _ => x))),fun c => ?_⟩
  simpa only [factor,ite_eq_left (show i ∈ blocked C from mem_filter.mpr ⟨mem_univ _,hi⟩)]
    using (hA c).le

abbrev ProductSet (A : Fin q → Finset X) := ∀ i, ↥(A i)
def entries (A : Fin q → Finset X) (p : ProductSet A) (i : Fin q) := (p i).val

omit [Nonempty X] in
theorem projected_count (A : Fin q → Finset X) (c : J) :
    (univ.filter fun p : ProductSet A => C (entries A p) = c).card ≤
      ∏ i, ((A i).filter (Projects C i c)).card := by
  let U := univ.filter fun p : ProductSet A => C (entries A p) = c
  let proj (p : U) (i) : (A i).filter (Projects C i c) :=
    ⟨(p.val i).val,mem_filter.mpr ⟨(p.val i).property,entries A p.val,rfl,
      (mem_filter.mp p.property).2⟩⟩
  have hi : Function.Injective proj := by
    intro v w h
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z : ↥((A i).filter (Projects C i c)) => z.val) (congrFun h i)))
  simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_le_of_injective proj hi

end LogRank.Fibre
