import PunctualWords

/-! The finite interior values other than the product of the labels
can be deleted from the ordered monodromy relation. The node sets and
the matrices of columns may differ from one value to the next. -/

namespace Punctual

open scoped Matrix

variable {G N : Type*} [CommMonoid G] [Fintype N]

theorem off_product {s : N → G} {a : N → N} {t : G}
    (hp : (∏ j, s (a j)) = t) (ht : t ≠ ∏ j, s j) :
    ¬ Function.Bijective a := by
  intro ha
  exact ht (hp.symm.trans ((Equiv.ofBijective a ha).prod_comp s))

variable {F U I R : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup U] [Module F U] [Fintype I] [DecidableEq N]

theorem off_product_trivial
    {s : N → G} {t : R → G} {L : R → Type*} [∀ r, Fintype (L r)]
    {lab : ∀ r, L r → N → N} {d : ℕ}
    {M : ∀ r, Matrix I (L r) F} {J : Matrix I I F} {c : R → F}
    {i : U →ₗ[F] (I → F)} {T : R → Module.End F (I → F)}
    {S : R → Module.End F U}
    (hi : Function.Injective i) (ht : ∀ r x, T r (i x) = i (S r x))
    (hp : ∀ r a, (∏ j, s (lab r a j)) = t r)
    (hn : ∀ r, t r ≠ ∏ j, s j)
    (hT : ∀ r, T r - 1 = c r • (M r * (M r)ᵀ * J).mulVecLin)
    (hP : ∀ r x, LocalPairings (lab r) d (((M r)ᵀ * J).mulVecLin (i x))) :
    ∀ r, S r = 1 := by
  intro r
  apply LinearMap.ext
  intro x
  apply hi
  rw [one_apply_eq_self, ← ht]
  exact other_value (fun a => off_product (hp r a) (hn r)) (hT r) (hP r) x

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem delete_trivial_factors {S : R → Module.End F U} (h : ∀ r, S r = 1)
    (rs : List R) : (rs.map S).prod = 1 := by
  apply List.prod_eq_one
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  exact h r

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem identity_coefficient {L₀ : Type*} {lab₀ : L₀ → N → N} {e : L₀}
    (he : lab₀ e = id) : alternating F lab₀ e = 1 := by
  classical
  have hb : Function.Bijective (lab₀ e) := by rw [he]; exact Function.bijective_id
  have ht : Equiv.ofBijective _ hb = 1 := Equiv.ext fun j => congrFun he j
  rw [alternating, dite_eq_left hb, ht, parity, map_one, Units.val_one, Int.cast_one]

/-- Linear part of the product-pencil argument, allowing arbitrary extra
collisions, including those at the distinguished product. The relation
keeps the full ordered lists of meridians on either side of S. -/
theorem product_relation [FiniteDimensional F U]
    {s : N → G} {t : R → G} {L : R → Type*} [∀ r, Fintype (L r)]
    {lab : ∀ r, L r → N → N} {d : ℕ}
    {M : ∀ r, Matrix I (L r) F} {J : Matrix I I F} {c : R → F}
    {i : U →ₗ[F] (I → F)} {T : R → Module.End F (I → F)}
    {S : R → Module.End F U}
    {L₀ : Type*} [Fintype L₀] {lab₀ : L₀ → N → N} {e : L₀}
    {M₀ : Matrix I L₀ F} {T₀ : Module.End F (I → F)} {c₀ : F}
    {A B S₀ : Module.End F U} {C : Submodule F (I → F)} {v : U}
    (rs qs : List R)
    (hi : Function.Injective i) (ht : ∀ r x, T r (i x) = i (S r x))
    (hp : ∀ r a, (∏ j, s (lab r a j)) = t r)
    (hn : ∀ r, t r ≠ ∏ j, s j)
    (hT : ∀ r, T r - 1 = c r • (M r * (M r)ᵀ * J).mulVecLin)
    (hP : ∀ r x, LocalPairings (lab r) d (((M r)ᵀ * J).mulVecLin (i x)))
    (he : lab₀ e = id)
    (ha : IsNilpotent (A - 1)) (hb : IsNilpotent (B - 1))
    (hs : SemisimplePair A B)
    (hprod : A * (rs.map S).prod * S₀ * (qs.map S).prod = B)
    (ht₀ : ∀ x, T₀ (i x) = i (S₀ x))
    (hC : IsCompl (LinearMap.range i) C) (hTC : Stable T₀ C)
    (hJ : Function.Surjective J.mulVecLin) (hc : c₀ ≠ 0)
    (hT₀ : T₀ - 1 = c₀ • (M₀ * M₀ᵀ * J).mulVecLin)
    (hv : M₀.mulVecLin (alternating F lab₀) = i v)
    (hP₀ : ∀ x, LocalPairings lab₀ d ((M₀ᵀ * J).mulVecLin (i x))) :
    M₀.mulVecLin (alternating F lab₀) = 0 ∧ alternating F lab₀ e = 1 := by
  have h := off_product_trivial hi ht hp hn hT hP
  rw [delete_trivial_factors h rs, delete_trivial_factors h qs, mul_one, mul_one] at hprod
  refine ⟨?_, identity_coefficient he⟩
  exact alternating_vanishes he ha hb hs hprod hi ht₀ hC hTC hJ hc hT₀ hv hP₀

end Punctual
