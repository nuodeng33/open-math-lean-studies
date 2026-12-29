module

public import RankCompetition.TR05.JetTerminalNetData

/-!
Row capacity with independent incoming and outgoing sets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable [Fintype I] (D : Net I)

def inputs (i : I) : Finset I := univ.filter fun s => D.f i ∈ D.F s
def busy (i : I) := insert i (insert (D.f i) (D.inputs i))
def slots (i : I) := ∑ s ∈ D.inputs i, D.n s
def gap (b : ℕ) (i : I) := b - D.n (D.f i) - D.slots i
def low (a : ℕ) (i : I) := a - (D.n i-D.rem a i)
def slack (a : ℕ) (i : I) := if D.rem a i=0 then D.n i-1 else 0
def price (a b : ℕ) (i : I) :=
  let j := D.n (D.f i)
  a*b-(a-j)*(b-j) + (a-j)*D.slots i + (D.n i * D.rem a i + 1)
def charge (a b : ℕ) (i : I) :=
  D.price a b i + ∑ s ∈ (D.busy i)ᶜ, D.n s

/-- A zero residual is allowed. Incoming and outgoing sets are independent. -/
structure Flexible (a b r : ℕ) : Prop where
  count : ∑ i, D.n i = r
  fewer : Fintype.card I < r
  pos : ∀ i, 0 < D.n i
  small : ∀ i, D.n i < a
  diff : ∀ i, D.f i ≠ i
  own : ∀ i, i ∉ D.F i
  other : ∀ i, D.f i ∉ D.F i
  room : ∀ i, D.n (D.f i)+D.slots i ≤ b
  stage : ∀ i, D.cost a i + 1 ≤ D.n i
  free : ∀ i, D.F i ⊆ D.inputs i ∨ a-D.n (D.f i) ≤ D.low a i
  plain : ∀ i, D.rem a i=0 → D.n i ≤ min (a-D.n (D.f i)) (D.low a i) * D.gap b i
  lift : ∀ i, 0<D.rem a i → ∃ k, k≤a-D.n (D.f i) ∧ k≤D.low a i ∧
    D.rem a i < k ∧ D.n i * D.rem a i + 1 ≤ k * D.gap b i ∧
    (k+D.rem a i ≤ D.n i ∨ D.n i ≤ D.gap b i)
  total : ∀ i, D.charge a b i + D.slack a i ≤ a*b

end Net

end Terminal

end RankCompetition.TR05.Jet
