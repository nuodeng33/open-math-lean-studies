import JointRootFibre

namespace JointRoot

universe u v w

theorem joint {ι : Type v} [Fintype ι] {R : Type u} [CommRing R]
    {I : ι → Ideal R} (hI : PairwiseOnly I) (K : Ideal R)
    (hK : ∀ i, K ⊔ I i = ⊤) (t : R)
    (a b h inv : ι → R)
    (hi : ∀ i, h i * inv i - 1 ∈ I i)
    (hm : ∀ i j, i ≠ j → Quartic (a i) (b i) - (h i)^2 ∈ I i ⊔ I j) :
    ∃ P : R, ∀ e : R, e ∈ K → (∀ i, e ∈ I i) →
      t - (P+e) ∈ K ∧ Fits I (localValue a b inv) (P+e) ∧
      ∀ i, Quartic (a i) (b i) - (P+e)*h i^2 ∈ I i ∧
        ∀ {S : Type w} [CommRing S] (φ : R →+* S), (∀ z ∈ I i, φ z = 0) →
          ∀ W : S, W^2 = φ (P+e) →
            (W * φ (h i))^2 = Quartic (φ (a i)) (φ (b i)) ∧
            ∀ k s y : S, k^4 = -1 → s^2 = 2 → (φ (a i) + k*φ (b i))*y = 1 →
              (s*(W*φ (h i))*y^2)^2 =
                ((φ (a i)-k*φ (b i))*y)^3 + (φ (a i)-k*φ (b i))*y := by
  obtain ⟨P, hP, hp⟩ := (withExtra hI K hK t).mpr (common hi hm)
  refine ⟨P, ?_⟩
  intro e hke he
  have hx := preserve hP he
  refine ⟨?_, hx, ?_⟩
  · rw [← sub_sub]
    exact K.sub_mem hp hke
  intro i
  have hj := assemble hi hx i
  refine ⟨hj, ?_⟩
  intro S sR φ hφ W hW
  have hw := specialise hj φ hφ hW
  exact ⟨hw, fun _ _ _ hk hs hy => affine hw hk hs hy⟩

end JointRoot
