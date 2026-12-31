import OddTorsion
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace OddSource

open MulAction

variable {G I R : Type*} [Group G] [Finite G] [Finite I] [MulAction G I]
  [IsPretransitive G I] [CommRing R] [IsDomain R] {p a : ℕ} [Fact p.Prime]
  {w : List I}

theorem rootDetect (hd : Nat.card I = p ^ a)
    (hw : ¬ p ∣ w.length) (z : I → Rˣ) (hz : ∀ i, z i ^ p = 1)
    (hread : ∀ g : G, (w.map fun i => z (g • i)).prod = 1) : z = 1 := by
  let emb : Test G Rˣ p w → (I → rootsOfUnity p R) :=
    fun f i => ⟨f.val i, (mem_rootsOfUnity p _).mpr (f.property.1 i)⟩
  have hinj : Function.Injective emb := by
    intro f g h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have : Finite (Test G Rˣ p w) := Finite.of_injective emb hinj
  exact congrArg Subtype.val (testTrivial hd hw (⟨z, hz, hread⟩ : Test G Rˣ p w))

theorem oddDetect (hd : Nat.card I = 2 ^ a)
    (hw : Odd w.length) (z : I → Rˣ) (hz : ∀ i, z i ^ 2 = 1)
    (hread : ∀ g : G, (w.map fun i => z (g • i)).prod = 1) : z = 1 :=
  rootDetect hd hw.not_two_dvd_nat z hz hread

end OddSource
