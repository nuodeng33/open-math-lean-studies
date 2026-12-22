module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Basic

@[expose] public section

/-!
# Ordered B, constant shift and free readouts

* ebd7f53001554bc0566b20fc881f3adabeaf2797,
  MultiplicationBudget/degree32/synthesis/reflection-rank.md, lines 11–22.
* 084c682fdabdd61b3dacb44b6bfecb195a22f322,
  MultiplicationBudget/general-degree/REFLECTION-RANK.md, lines 24–46.

The first identity applies in particular in the polynomial ring. Free low
coefficients are added after multiplication, not quotiented out inside it.
The fiber equivalence works with arbitrary coefficient types. It does not
assert generic finiteness, a dimension bound, or parity of the ordered chart.
-/

namespace MonographABC.OrderedChart

/-- Move b from the C coefficient of V to the constant slot of U.
Here W denotes p X⁴ + q X² + x X and L the independent low readout. -/
theorem absorb_constant {R : Type*} [CommRing R] (C D a W b P g L : R) :
    C * D * (D + a*C + W) + (b*C + P)*D + (g*C + L) =
    C * D * (D + a*C + (W + b)) + D*P + g*C + L := by
  ring

variable {A B E : Type*} [AddCommGroup E]

/-- A is the ordered active parameter space and E is the space of
free readouts (degrees 0, 1, 2, 4). The low part of the active polynomial
need not vanish. -/
def full (high : A → B) (low : A → E) (x : A × E) : B × E :=
  (high x.1, low x.1 + x.2)

/-- Forgetting the readout variables on a fiber has a canonical inverse. -/
def fiberEquiv (high : A → B) (low : A → E) (y : B) (l : E) :
    {x : A × E // full high low x = (y, l)} ≃ {a : A // high a = y} where
  toFun x := ⟨x.val.1, congrArg Prod.fst x.property⟩
  invFun a := ⟨(a.val, l - low a.val), by
    simp only [full, a.property, add_sub_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h : low x.val.1 + x.val.2 = l := congrArg Prod.snd x.property
      change l - low x.val.1 = x.val.2
      exact (congrArg (fun v => v - low x.val.1) h.symm).trans
        (add_sub_cancel_left _ _)
  right_inv a := rfl

/-- The equality of finite counts does not require any genericity assumption. -/
theorem fiber_card (high : A → B) (low : A → E) (y : B) (l : E)
    [Fintype {x : A × E // full high low x = (y, l)}]
    [Fintype {a : A // high a = y}] :
    Fintype.card {x : A × E // full high low x = (y, l)} =
    Fintype.card {a : A // high a = y} :=
  Fintype.card_congr (fiberEquiv high low y l)

#print axioms absorb_constant
#print axioms full
#print axioms fiberEquiv
#print axioms fiber_card

end MonographABC.OrderedChart
