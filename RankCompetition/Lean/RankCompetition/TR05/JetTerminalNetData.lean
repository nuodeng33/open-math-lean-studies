module

public import RankCompetition.TR05.JetTerminalCycle
public import RankCompetition.TR05.JetCircuitLift

/-!
Several simultaneous primary receivers per block. The cost includes every other radial list.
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
/-- The block at i has primary receivers F i, and a single final receiver f i. -/
structure Net (I : Type) where
  n : I → ℕ
  F : I → Finset I
  f : Equiv.Perm I

namespace Net

variable (D : Net I)

def keep (i : I) : Finset I := insert i (insert (D.f i) (D.F i))
def cost (a : ℕ) (i : I) := ∑ s ∈ D.F i, (a-D.n s-1)
def rem (a : ℕ) (i : I) := D.n i - 1 - D.cost a i
def margin (b : ℕ) (i : I) := b - D.n (D.f i) - ∑ s ∈ D.F i, D.n s
def width (a : ℕ) (i : I) := min (a-D.n (D.f i)) (D.n i-D.rem a i)
def baseCost (a b : ℕ) (i : I) :=
  let j := D.n (D.f i)
  a*b-(a-j)*(b-j) + (a-j)*(∑ s ∈ D.F i, D.n s) + (D.n i * D.rem a i + 1)

variable [Fintype I]
def bill (a b : ℕ) (i : I) :=
  D.baseCost a b i + ∑ s ∈ (D.keep i)ᶜ, D.n s

structure Valid (a b r : ℕ) : Prop where
  count : ∑ i, D.n i = r
  fewer : Fintype.card I < r
  pos : ∀ i, 0 < D.n i
  small : ∀ i, D.n i < a
  diff : ∀ i, D.f i ≠ i
  own : ∀ i, i ∉ D.F i
  other : ∀ i, D.f i ∉ D.F i
  recv : ∀ i s, s ∈ D.F i ↔ D.f i ∈ D.F s
  slots : ∀ i, D.n (D.f i)+(∑ s ∈ D.F i, D.n s) ≤ b
  left : ∀ i, D.width a i + (D.n i-D.rem a i) ≤ a
  active : ∀ i, 0 < D.rem a i
  extra : ∀ i, D.rem a i < D.width a i
  capacity : ∀ i, D.n i * D.rem a i + 1 ≤ D.width a i * D.margin b i
  total : ∀ i, D.bill a b i ≤ a*b

end Net

end Terminal

end RankCompetition.TR05.Jet
