import KSFullDeckTangent

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

def exhibits (T : Data A) (F H : V → A) :=
  T.equal F H ∧ ∃ x y, T.witnesses F x ∧ T.witnesses H y ∧ T.nerve.cech.EqualNonzero x y

theorem Data.realize {T : Data A} {F H : V → A} (h : T.equal F H) :
    exhibits T F H := ⟨h,T.existsPair h⟩

def table (L : LatticeMap) :=
  (∀ i j : Bool,
     let v := slots (Reflection.which i j)
     exhibits (between L v i j).data (via L v false i j) (via L v true i j)) ∧
  (∀ p : Bool, exhibits (ambient L (slots 4) p).data
      (source L (slots 4) p false) (source L (slots 4) p true)) ∧
  (∀ p : Bool, exhibits (pairing L (slots 5) p).data
      (target L (slots 5) p false) (target L (slots 5) p true))

theorem routes (L : LatticeMap) : table L :=
  ⟨fun i j => Data.realize (middleGlobal L i j),
    fun p => Data.realize (sourceGlobal L p),fun p => Data.realize (targetGlobal L p)⟩

theorem projectedSlots (k : Fin 6) (z : V) :
    planeMap k z = fun i => KSSeed.quotient (input (KSPatch.vector (slots k) i) z) :=
  congrArg KSOuter.Atlas.project (inSlots z k).symm

theorem all (j : Bool) :
    (∀ k, planeMap k '' {x | plane x} = surface k) ∧
    (∀ k x, plane x → ∀ y, plane y →
      (planeMap k x = planeMap k y ↔ ∃! a, shift a x = y)) ∧
    (∀ k z, planeMap k z =
      fun i => KSSeed.quotient (input (KSPatch.vector (slots k) i) z)) ∧
    (∀ a z t, (gauge (before j) a z t).A =
      (before j).pull (charge t a) (input t z)) ∧
    (∀ a z, KSCov.replace (reversing (before j) z) (gauge (before j) a z) =
      reversing (before j) (shift a z)) ∧ table (before j) :=
  ⟨cover,torsor,projectedSlots,forwardEntry _,replaced _,routes _⟩

end
end KSDeck