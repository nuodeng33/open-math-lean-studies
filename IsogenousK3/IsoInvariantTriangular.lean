import IsoInvariantProbe
import IsoInvariantForms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace IsoInvariant

open Iso Finset
open scoped Classical

variable {K I : Type*} [Field K]

theorem pair_distinct (a b : K) {l m : Label} (hne : l ≠ m) :
    pair a b (vec K l) (vec K m) = 0 := by
  cases l <;> cases m <;> simp_all [pair, vec, unit_dot]

theorem first_nonzero {l : Label} (hn : (vec K l).1 ≠ 0) : l = none := by
  cases l with
  | none => rfl
  | some a => exact (hn rfl).elim

variable [LinearOrder I] (e : I ↪ Axis)

theorem probe_mate (τ : Matching I) {i j : I} (hne : i ≠ j)
    (hh : probe e τ i = probe e τ j) (hn : i ≠ τ.val i) : j = τ.val i := by
  have hj : j ≠ τ.val j := by
    intro h
    exact hn ((probe_none e τ i).mp (hh.trans ((probe_none e τ j).mpr h)))
  rw [probe, probe, ite_eq_right hn, ite_eq_right hj] at hh
  have hm := e.injective (Option.some.inj hh)
  rcases le_total i (τ.val i) with hi | hi <;> rcases le_total j (τ.val j) with hj | hj
  · rw [min_eq_left hi, min_eq_left hj] at hm
    exact (hne hm).elim
  · rw [min_eq_left hi, min_eq_right hj] at hm
    rw [hm, twice]
  · rw [min_eq_right hi, min_eq_left hj] at hm
    exact hm.symm
  · rw [min_eq_right hi, min_eq_right hj] at hm
    exact (hne (τ.property.injective hm)).elim

variable [Fintype I] (α β : I → I → K)

/-- Rows are matching tests. Columns are the proposed invariant monomials. -/
def readEntry (τ σ : Matching I) : K := coeff (pairing α β σ) (probe e τ)

theorem diagonal (σ : Matching I) :
    readEntry e α β σ σ = ∏ i ∈ edges σ, α i (σ.val i) := by
  rw [readEntry, coeff, pairing_apply, monomial]
  have hg : ∏ i ∈ gaps σ, (vec K (probe e σ i)).1 = 1 := by
    apply prod_eq_one
    intro i hi
    rw [(probe_none e σ i).mpr (mem_gaps.mp hi)]
    rfl
  rw [hg, mul_one]
  apply prod_congr rfl
  intro i hi
  rw [probe_twice, probe, ite_eq_right (mem_edges.mp hi).ne]
  simp [pair, vec, unit_dot]

theorem triangular {τ σ : Matching I} (hn : readEntry e α β τ σ ≠ 0)
    (hcard : (gaps τ).card ≤ (gaps σ).card) : σ = τ := by
  rw [readEntry, coeff, pairing_apply, monomial, mul_ne_zero_iff, prod_ne_zero_iff,
    prod_ne_zero_iff] at hn
  have he : gaps σ = gaps τ := by
    refine eq_of_subset_of_card_le ?_ hcard
    intro i hi
    exact mem_gaps.mpr ((probe_none e τ i).mp (first_nonzero (hn.2 i hi)))
  have hedge : ∀ i, i < σ.val i → σ.val i = τ.val i := by
    intro i hi
    apply probe_mate e τ hi.ne
    · by_contra hne
      exact hn.1 i (mem_edges.mpr hi) (pair_distinct _ _ hne)
    intro hi'
    exact hi.ne (mem_gaps.mp (he.symm ▸ mem_gaps.mpr hi' : i ∈ gaps σ))
  apply Subtype.ext
  funext i
  rcases lt_trichotomy i (σ.val i) with h | h | h
  · exact hedge i h
  · have hi : i ∈ gaps τ := he ▸ mem_gaps.mpr h
    exact h.symm.trans (mem_gaps.mp hi)
  have hu := hedge (σ.val i) (by simpa using h)
  rw [twice] at hu
  exact τ.property.injective (by rw [twice, hu.symm])

noncomputable def readMap : (Matching I → K) →ₗ[K] (Matching I → K) where
  toFun c := fun τ => ∑ σ, c σ * readEntry e α β τ σ
  map_add' c d := by
    funext τ
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' u c := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem read_injective (ha : ∀ i j, i < j → α i j ≠ 0) :
    Function.Injective (readMap e α β) := by
  intro c d he
  by_contra hne
  let s := univ.filter fun σ : Matching I => c σ ≠ d σ
  have hs : s.Nonempty := by
    by_contra hn
    apply hne
    funext σ
    by_contra hu
    exact hn ⟨σ, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  obtain ⟨τ, hτ, hmin⟩ := exists_min_image s (fun σ => (gaps σ).card) hs
  have hh : (∑ σ, c σ * readEntry e α β τ σ) =
      ∑ σ, d σ * readEntry e α β τ σ := congrFun he τ
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single τ] at hh
  · rw [← sub_mul, diagonal] at hh
    have hu : ∏ i ∈ edges τ, α i (τ.val i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => ha _ _ (mem_edges.mp hi)
    exact (mem_filter.mp hτ).2 (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hu))
  · intro σ _ hστ
    by_cases hd : c σ = d σ
    · rw [hd, sub_self]
    have hl := hmin σ (mem_filter.mpr ⟨mem_univ _, hd⟩)
    have hz : readEntry e α β τ σ = 0 := by
      by_contra h
      exact hστ (triangular e α β h hl)
    rw [hz, mul_zero, mul_zero, sub_self]
  · simp

theorem interpolate (ha : ∀ i j, i < j → α i j ≠ 0) (v : Matching I → K) :
    ∃ c : Matching I → K, ∀ τ, (∑ σ, c σ * readEntry e α β τ σ) = v τ := by
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective (read_injective e α β ha) v
  exact ⟨c, fun τ => congrFun hc τ⟩

end IsoInvariant
