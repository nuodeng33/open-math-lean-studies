import RigidityTop
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.Basic

noncomputable section
open Module Polynomial Filter
namespace ImageRigidity

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r : ℕ} {L : Filter I} {E : I → Submodule K V}
  {R : Type*} [CommRing R] {C₀ : R[X]}

/-- The geometric input for a family of half-dimensional planes.
The only graph input involves a single fixed constant subspace at a time. -/
structure ClassData (E : I → Submodule K V) (L : Filter I) (C₀ : R[X]) (r : ℕ) : Prop where
  ambient : finrank K V = 2 * r
  planes : ∀ᶠ x in L, finrank K (E x) = r
  pure : Pure C₀ r
  graph : ∀ W : Submodule K V, finrank K W ≤ r →
    (∃ᶠ x in L, ¬ Disjoint (E x) W) → FlagData C₀ r (finrank K W)

namespace ClassData

omit [FiniteDimensional K V] in
theorem avoid (d : ClassData E L C₀ r) (W : Submodule K V) (hw : finrank K W ≤ r) :
    ∀ᶠ x in L, Disjoint (E x) W := by
  have h : ¬ ∃ᶠ x in L, ¬ Disjoint (E x) W :=
    fun h => d.pure.no_flag hw (d.graph W hw h)
  exact (not_frequently.mp h).mono fun _ hx => not_not.mp hx

theorem complement (d : ClassData E L C₀ r) (W : Submodule K V)
    (hw : finrank K W = r) : ∀ᶠ x in L, E x ⊔ W = ⊤ := by
  refine (d.planes.and (d.avoid W hw.le)).mono ?_
  rintro x ⟨hx, h⟩
  have hsum := (E x).finrank_sup_add_finrank_inf_eq W
  have hzero : finrank K ↥(E x ⊓ W) = 0 := Submodule.finrank_eq_zero.mpr h.eq_bot
  apply Submodule.eq_top_of_finrank_eq
  rw [d.ambient]
  omega

theorem spanning [L.NeBot] (d : ClassData E L C₀ r) {W : Submodule K V}
    (h : ∀ᶠ x in L, E x ≤ W) : W = ⊤ := by
  obtain ⟨x, hx, hW⟩ := (d.planes.and h).exists
  obtain ⟨y, htop, h'⟩ := ((d.complement (E x) hx).and h).exists
  exact top_unique (htop ▸ (sup_le h' hW : E y ⊔ E x ≤ W))

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {E' : I → Submodule K V'} {S : Type*} [CommRing S] {C' : S[X]} {T : V →ₗ[K] V'}

omit [FiniteDimensional K V'] in
theorem small_range [L.NeBot] (d : ClassData E L C₀ r) (d' : ClassData E' L C' r)
    (h : ∀ᶠ x in L, ∀ v ∈ E x, T v ∈ E' x) (hs : finrank K T.range ≤ r) :
    T = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply d.spanning
  refine (h.and (d'.avoid T.range hs)).mono ?_
  rintro x ⟨hx, hx'⟩ v hv
  exact Submodule.disjoint_def.mp hx' (T v) (hx v hv) ⟨v, rfl⟩

omit [FiniteDimensional K V] in
theorem image_eq (d : ClassData E L C₀ r) (d' : ClassData E' L C' r)
    (h : ∀ᶠ x in L, ∀ v ∈ E x, T v ∈ E' x) (hk : finrank K T.ker ≤ r) :
    ∀ᶠ x in L, (E x).map T = E' x := by
  refine (((d.planes.and d'.planes).and h).and (d.avoid T.ker hk)).mono ?_
  rintro x ⟨⟨⟨hx, hx'⟩, him⟩, hdis⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.map_le_iff_le_comap.mpr (fun v hv => him v hv)
  · have hinj : Function.Injective (T.domRestrict (E x)) :=
      LinearMap.injective_domRestrict_iff.mpr hdis
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hx, hx']

theorem dichotomy [L.NeBot] (d : ClassData E L C₀ r) (d' : ClassData E' L C' r)
    (h : ∀ᶠ x in L, ∀ v ∈ E x, T v ∈ E' x) :
    T = 0 ∨ Function.Bijective T := by
  by_cases hs : finrank K T.range ≤ r
  · exact .inl (d.small_range d' h hs)
  have hK := T.finrank_range_add_finrank_ker
  rw [d.ambient] at hK
  have eq := d.image_eq d' h (by omega)
  have sur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply d'.spanning
    refine eq.mono fun x hx => ?_
    rw [← hx]
    rintro _ ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  exact .inr ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (d.ambient.trans d'.ambient.symm)).mpr sur, sur⟩

end ClassData
end ImageRigidity
