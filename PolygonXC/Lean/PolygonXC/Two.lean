module

public import PolygonXC.One
import Mathlib.Combinatorics.Pigeonhole

/-!
# Width two on a tangent curve

After clearing the positive row and column factors, three samples on three
distinct rows have determinant twice the product of two Vandermonde factors.
A width-two dictionary cannot produce all three. Thus a finite test set of
size `2j+1` suffices to obstruct a menu with at most `j` dictionaries.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Dictionary

variable {n : ℕ} {t : Fin n → ℝ}

private def minorThree (a b c d e f g h i : ℝ) : ℝ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

private lemma distance_minor (x y z u v w : ℝ) :
    minorThree ((x-u)^2) ((x-v)^2) ((x-w)^2)
      ((y-u)^2) ((y-v)^2) ((y-w)^2) ((z-u)^2) ((z-v)^2) ((z-w)^2) =
      2 * (x-y) * (x-z) * (y-z) * (u-v) * (u-w) * (v-w) := by
  unfold minorThree
  ring

private lemma plane_minor (a b c d e f p q r s u v : ℝ) :
    minorThree (a*p+b*q) (a*r+b*s) (a*u+b*v)
      (c*p+d*q) (c*r+d*s) (c*u+d*v) (e*p+f*q) (e*r+f*s) (e*u+f*v) = 0 := by
  unfold minorThree
  ring

private lemma unscale {D : Dict n 2} {a : Coef 2} {u : ℝ}
    (ha : readout D a = sweep t u) (i : Fin n) :
    (t i - u)^2 = (mass (t i) * (D i 0).val) * (mass u * (a 0).val) +
      (mass (t i) * (D i 1).val) * (mass u * (a 1).val) := by
  have h := congrFun ha i
  simp only [readout, Fin.sum_univ_two, sweep] at h
  rw [← (eq_div_iff (mul_pos (mass_pos _) (mass_pos _)).ne').mp h]
  ring

private lemma no_shared_plane (hn : 3 ≤ n) (ht : StrictMono t)
    {u v w : ℝ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (D : Dict n 2) (a b c : Coef 2)
    (ha : readout D a = sweep t u) (hb : readout D b = sweep t v)
    (hc : readout D c = sweep t w) : False := by
  obtain ⟨i, k, l, hik, hil, hkl⟩ :=
    Fintype.two_lt_card_iff.mp (show 2 < Fintype.card (Fin n) by simpa)
  have h := distance_minor (t i) (t k) (t l) u v w
  simp only [unscale ha, unscale hb, unscale hc, plane_minor] at h
  have hz := h.symm
  simp [mul_eq_zero, sub_eq_zero, ht.injective.ne hik, ht.injective.ne hil,
    ht.injective.ne hkl, huv, huw, hvw] at hz

theorem width_two_positive [NeZero n] (hn : 3 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    {j : ℕ} (hj : 1 ≤ j) : 0 < curveErr t 2 j := by
  have hlt : mark t 0 < mark t n := by
    apply ht
    simp only [Fin.mk_lt_mk]
    omega
  let I := Set.Icc (mark t 0) (mark t n)
  let _ : Infinite I := (Set.Icc_infinite hlt).to_subtype
  let e := Infinite.natEmbedding I
  let u : Fin (j*2+1) → ℝ := fun i ↦ (e i.val).val
  have hu : Function.Injective u := Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  let A : Fin n → Fin (j*2+1) → ℝ := fun p l ↦ sweep t (u l) p
  have hin (l) : columns A l ∈ curve t := ⟨u l, (e l.val).property, rfl⟩
  apply lt_of_lt_of_le _ (finite_le_curve t A hin 2 hj)
  have hw : 0 ≤ menuValue A 2 j := by
    rw [menuValue_eq A _ hj]
    exact Metric.infDist_nonneg
  refine lt_of_le_of_ne hw ?_
  intro he
  obtain ⟨D, σ, a, ha⟩ := outputs_mem.mp ((menuValue_zero_iff A _ hj).mp he.symm)
  obtain ⟨z, hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card σ (n := 2) (by simp)
  obtain ⟨i, k, l, hi, hk, hl, hik, hil, hkl⟩ := Finset.two_lt_card_iff.mp hz
  have hread (b) (h : σ b = z) : readout (D z) (a b) = sweep t (u b) := by
    rw [← h]
    exact ha b
  exact no_shared_plane hn ht (hu.ne hik) (hu.ne hil) (hu.ne hkl) (D z) (a i) (a k) (a l)
    (hread i (Finset.mem_filter.mp hi).2) (hread k (Finset.mem_filter.mp hk).2)
    (hread l (Finset.mem_filter.mp hl).2)

end PolygonXC.Dictionary
