import NodeJumpRank
import NodeJumpSplit

/-! Combined numerical and Lie-algebra statement for the two ninety-slot systems. -/

namespace NodeJump
variable {G M K : Type*} [AddCommGroup G] [Field K] [CharZero K]

def TrivialFinite (P : Profile M G) : Prop :=
  ∀ p, 0 < P.dim p → FiniteList P p →
    P.rank p = 0 ∧ (∀ g, 0 < P.jumps p g → g = 0)

theorem trivial {A : Type*} {b : (Slot A → ℤ) →+ G}
    (hb : Complete b) (hg : Function.Surjective b) (P : Profile M G) :
    TrivialFinite P := by
  intro p hd hp
  refine ⟨rank_zero P p hp hd,?_⟩
  intro g
  obtain ⟨x,rfl⟩ := hg g
  exact jump_zero P hb p hp x

/-- The geometric inputs are separated: the convolution profile, the two objects,
a separating character, and two Tannakian implications. -/
theorem joint90 (P : Profile M G) (v w : M)
    (hv : P.rank v = 4) (hw : P.rank w = 5)
    (dv : P.dim v = 90) (dw : P.dim w = 90)
    (b : (Slot (Fin 30) → ℤ) →+ G)
    (hb : Complete b) (hg : Function.Surjective b)
    (ρ : G → K) (hr : Faithful ρ) (R : Pairs (Slot (Fin 30)) K)
    (h : Joint R (ratio b ρ) (ratio b ρ))
    (irred : TrivialFinite P → NoBlock (side R) ∧ NoBlock (side (swap R)))
    (adj : IsZero (core R) → IsZero (core (swap R)) →
      P.mul v (P.dual v) = P.mul w (P.dual w)) :
    TrivialFinite P ∧ Full R := by
  have ht := trivial hb hg P
  obtain ⟨iv,iw⟩ := irred ht
  refine ⟨ht, split_lie hb hr h iv iw ?_⟩
  rintro ⟨a,c⟩
  exact separate P v w hv hw dv dw (adj a c)

end NodeJump
