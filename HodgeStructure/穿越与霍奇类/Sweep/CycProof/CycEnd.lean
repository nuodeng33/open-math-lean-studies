import CycTorsion

/-! Assemble the three-slot quotient from the two-slot pairing and
    the legitimate compact transfer, allowing unbounded extra classes upstairs. -/
namespace CycEnd
open CycGauge CycLevels CycTable CycGrid CycQuot CycDual CycTorsion
variable {N : ℕ} [NeZero N] {I R D V U W : Type*}
  [AddCommGroup R] [AddCommGroup D] [AddCommGroup V]
  [AddCommGroup U] [AddCommGroup W]

structure Bundle (N : ℕ) [NeZero N] (I R D V : Type*)
    [AddCommGroup R] [AddCommGroup D] [AddCommGroup V] where
  block : I → Data N R D V
  act : ZMod N → R →+ R
  common : ∀ i, (block i).act = act
  unit : ∀ r, act 0 r = r
  compose : ∀ i j r, act (i+j) r = act i (act j r)
  joint : ∀ a : I → Row N, (∀ i, mass (a i) = 0) → ∃ r, ∀ i,
    (block i).slot ((block i).P.toD r) = a i

namespace Bundle
variable (F : Bundle N I R D V)

def board : Board N R I where
  cell := fun i => (F.block i).surface
  act := F.act
  common := F.common
  unit := F.unit
  compose := F.compose
  joint := F.joint

theorem descent (a : I → rows N) (h : F.board.admits a) :
    ∃ b c : I → Row N, (∀ i, mass (b i)=0) ∧ (∀ i, mass (c i)=0) ∧
      ∀ i, CycTable.norm (fun x y => b i x*c i y) = CycTable.lift (a i).val := by
  have h₀ := F.board.allZero h
  have each (i : I) : simple (a i).val := by
    apply simpleLower
    exact (test (show mass (a i).val=0 from (a i).property)).mp (congrFun h₀ i)
  choose b c hb hc he using each
  exact ⟨b,c,hb,hc,he⟩

structure Source (F : Bundle N I R D V) (U W : Type*) [AddCommGroup U] [AddCommGroup W] where
  base : AddSubgroup U
  pull : U →+ W
  basis : (I → rows N) →+ W
  lift : (I → rows N) →+ U
  pullLift : ∀ a, pull (lift a) = basis a
  inj : Function.Injective pull
  free : ∀ (n : ℕ), 0 < n → Function.Injective (fun v : W => n • v)
  tests : ∀ (n : ℕ), 0 < n → ∀ a v, n • v = basis a → ∃ b, n • b = a
  compact : ∀ x, x ∈ base → ∃ a, pull x = basis a
  invariant : ∀ a, lift a ∈ base → F.board.admits a
  trace : ∀ (a : I → rows N) (b c : I → Row N), (∀ i, mass (b i)=0) → (∀ i, mass (c i)=0) →
    (∀ i, CycTable.norm (fun x y => b i x*c i y) = CycTable.lift (a i).val) →
      lift a ∈ base

namespace Source
variable {F : Bundle N I R D V} (S : Source F U W)

theorem desc (a : I → rows N) : S.lift a ∈ S.base ↔ F.board.admits a := by
  refine ⟨S.invariant a,fun h => ?_⟩
  obtain ⟨b,c,hb,hc,he⟩ := F.descent a h
  exact S.trace a b c hb hc he

def tower : Tower F.board U W where
  base := S.base
  pull := S.pull
  basis := S.basis
  lift := S.lift
  pullLift := S.pullLift
  inj := S.inj
  free := S.free
  tests := S.tests
  compact := S.compact
  desc := S.desc

theorem complete :
    Nonempty (AddCommGroup.torsion (U ⧸ S.base) ≃+ (I → ZMod N)) :=
  S.tower.result

end Source
end Bundle
end CycEnd
