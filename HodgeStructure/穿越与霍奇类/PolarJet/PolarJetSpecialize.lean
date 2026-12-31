import PolarJetTotal

namespace PolarJet

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {E : Atlas I V} {a : R} {p m : ℕ}
    {R' W U J : Type*} [CommRing R'] [AddCommGroup W] [Module R' W]
    [AddCommGroup U] [Module R' U]

/-- The geometric input on the intersection of the regular submodule
and the submodule satisfying the fixed equation. Specialization is
only used on this intersection. -/
structure Transfer (S K : Submodule R V) (W : Type*) [AddCommGroup W]
    [Module R' W] (f : R') where
  value : V → W
  factor : ∀ v ∈ S ⊓ K, ∃ y : W, ∃ D : R' →+ W,
    (∀ a b, D (a*b) = a • D b + b • D a) ∧ value v = f • y + D f

theorem total_fraction (S K : Submodule R V) (F : Depth E) (x : V)
    (hx : x ∈ F.layer (p+1)) (A B : List I) (j : I)
    (h : a^m • corr E x A ∈ S)
    (H : ∀ i ∈ B, Nonempty (Change S a p (E.h i)))
    (P : Change S a p (E.r j)) (keep : Preserves E K.toAddSubgroup) (base : x ∈ K)
    (idx : Finset J) (s : J → R') (Q : W →ₗ[R'] U)
    (hole : ∀ i ∈ idx, ∀ z, Q ((s i)^(bound m p) • z) = 0)
    (f : R') (hf : f ∈ (denom idx s)^(numSteps idx.card (bound m p)))
    (T : Transfer S K W f) :
    Q (T.value (a^(bound m p) • proj E x (j :: (B ++ A)))) = 0 := by
  have hs := tail_numerator S K F x hx A B j h H P keep base
  obtain ⟨y,D,rule,hy⟩ := T.factor _ hs
  rw [hy]
  exact fraction_zero idx s (show 0 < bound m p by unfold bound; omega)
    Q hole D rule hf y

/-- Reverse ordering of indices is already incorporated in faces. -/
theorem truncation_terms (F : Depth E) (x : V) (hx : x ∈ F.layer (p+1))
    (closed : E.d x = 0) (L : List I) (k : ℕ) (clip : 2*p+1 ≤ L.length+k) :
    E.d (proj E x L) = -faces (proj E x) L ∧
    E.d (corr E x L) = faces (corr E x) L - proj E x L ∧
    (proj E x L = 0 ∨ (2*p-k < L.length ∧ L.length ≤ p+1)) := by
  refine ⟨closed_chain E closed L,coboundary E closed L,?_⟩
  by_cases hz : proj E x L = 0
  · exact Or.inl hz
  have hl := proj_window F hx L hz clip
  exact Or.inr ⟨hl.1,hl.2.1⟩

end PolarJet
