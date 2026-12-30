import TridentQuota

namespace Cross
variable {I K B : Type*} [AddCommGroup K] [CommRing B]
  {C : ℕ → Type*} [∀ i, Zero (C i)]
  {L : Layers K B C} (D : Cuts L)

theorem synthesis {s d : ℤ} (hs : s ≠ 0) (j : Bool)
    (x : K) (w : Series I) (reg : B → I → ℚ) (q : I → ℚ)
    (free : ∀ i < 3, Function.Injective (L.rat i))
    (T : ProductData D.r (fun i => L.ch i (anchored D x)))
    (H : ∀ i, point s d j ^ 2 * reg (delta D.p D.q D.r (L.ch 3 x)) i =
      measure s d j (w.l i) (w.m i) (w.n i) (q i))
    (Z U : I → ℚ) (A : AddSubgroup (I → ℚ))
    (aZ : Z ∈ A) (aU : U ∈ A) (aR : rightT s d w ∈ A)
    (cycle : ∀ z, reg (L.rat 3 z) ∈ A) :
    (∃ z : C 3, reg (L.rat 3 z) = values s d w) ∧
    (∀ v, (∀ i, integ (observed s d v i)) → target s d w v Z U ∈ A) ∧
    (∀ k : ℤ, pairs s d readings testD (testH d)
      (fun i => (k : ℚ)*values s d readings i) ↔ s ∣ k) := by
  obtain ⟨z,hz,_⟩ := one_cycle D hs j x w reg q free T H
  refine ⟨⟨z,hz⟩,?_,quota s d⟩
  intro v h
  apply in_span s d w v Z U A ((by_observation s d v).mp h) aZ aU aR
  rw [←hz]
  exact cycle z

end Cross
