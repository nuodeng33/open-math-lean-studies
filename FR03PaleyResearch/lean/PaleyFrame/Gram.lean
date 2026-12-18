/-
Exact Gram matrix of the Paley frame (Theorem 1(a) of results.md).
-/
import PaleyFrame.Basic

open Complex Finset
open scoped ComplexConjugate

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

lemma ringChar_ne_two (h4 : p % 4 = 1) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

lemma χ_apply (a : ZMod p) : χ p a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := rfl

/-- Sum over the nonzero quadratic residues via the character. -/
lemma two_mul_sum_QR (F : ZMod p → ℂ) :
    2 * ∑ r : QR p, F r.1 = (∑ r, F r - F 0) + ∑ r, χ p r * F r := by
  classical
  have h1 : ∑ r : QR p, F r.1 =
      ∑ r ∈ (univ : Finset (ZMod p)).filter (fun r => r ≠ 0 ∧ IsSquare r), F r := by
    unfold QR
    exact (Finset.sum_subtype _ (fun x => by simp) F).symm
  have hsplit : ∀ G : ZMod p → ℂ, ∑ r, G r = G 0 + ∑ r ∈ univ.erase 0, G r := by
    intro G; rw [Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  rw [h1, Finset.sum_filter, hsplit (fun r => if r ≠ 0 ∧ IsSquare r then F r else 0),
    hsplit F, hsplit (fun r => χ p r * F r)]
  have hc0 : χ p 0 * F 0 = 0 := by simp [χ_apply]
  rw [hc0]
  simp only [ne_eq, not_true_eq_false, false_and, if_false, zero_add, add_sub_cancel_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
  by_cases hs : IsSquare r
  · have : quadraticChar (ZMod p) r = 1 := (quadraticChar_one_iff_isSquare hr0).2 hs
    simp [hr0, hs, χ_apply, this]; ring
  · have : quadraticChar (ZMod p) r = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hs
    simp [hr0, hs, χ_apply, this]

lemma sum_ψ_mul (h : ZMod p) : ∑ r, ψ p (r * h) = if h = 0 then (p : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift h (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

lemma χ_sq_one {h : ZMod p} (hh : h ≠ 0) : χ p h * χ p h = 1 := by
  have := quadraticChar_sq_one (F := ZMod p) hh
  simp only [χ_apply, ← sq]
  rw [← Int.cast_pow, this, Int.cast_one]

lemma sum_χ_ψ_mul {h : ZMod p} (hh : h ≠ 0) : ∑ r, χ p r * ψ p (r * h) = χ p h * g p := by
  have key := gaussSum_mulShift (χ p) (ψ p) (Units.mk0 h hh)
  simp only [Units.val_mk0] at key
  have e : gaussSum (χ p) (AddChar.mulShift (ψ p) h) = ∑ r, χ p r * ψ p (r * h) := by
    unfold gaussSum; apply Finset.sum_congr rfl; intro r _; rw [AddChar.mulShift_apply, mul_comm h]
  rw [← e]
  have h2 := congrArg (fun z => χ p h * z) key
  simp only at h2
  rw [← mul_assoc, χ_sq_one hh, one_mul] at h2
  exact h2

lemma sum_χ (h4 : p % 4 = 1) : ∑ r, χ p r = 0 := by
  have := quadraticChar_sum_zero (ringChar_ne_two h4)
  simp only [χ_apply]
  exact_mod_cast this

lemma sqrt_inv_sq : (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) = 1 / p := by
  rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; ring

lemma sqrt_two_div_sq :
    ((Real.sqrt (2 / p) : ℝ) : ℂ) * ((Real.sqrt (2 / p) : ℝ) : ℂ) = 2 / p := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring

lemma p_ne_zero : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

lemma row_term (r : QR p) (x y : ZMod p) :
    conj (Φ p (some r) (some x)) * Φ p (some r) (some y) = 2 / p * ψ p (r.1 * (x - y)) := by
  simp only [Φ, map_mul, conj_ofReal]
  rw [← AddChar.map_neg_eq_conj, neg_neg]
  calc ((Real.sqrt (2 / p) : ℝ) : ℂ) * ψ p (r.1 * x) * (((Real.sqrt (2 / p) : ℝ) : ℂ) * ψ p (-(r.1 * y)))
      = (((Real.sqrt (2 / p) : ℝ) : ℂ) * ((Real.sqrt (2 / p) : ℝ) : ℂ)) *
          (ψ p (r.1 * x) * ψ p (-(r.1 * y))) := by ring
    _ = 2 / p * ψ p (r.1 * (x - y)) := by
          rw [sqrt_two_div_sq, ← AddChar.map_add_eq_mul]; congr 2; ring

/-- Gram matrix, finite columns: ⟨φ_x, φ_y⟩ = 1 if x = y, else g χ(x-y) / p. -/
theorem colInner_some_some (h4 : p % 4 = 1) (x y : ZMod p) :
    colInner p (some x) (some y) = if x = y then 1 else g p * χ p (x - y) / p := by
  have hp0 := p_ne_zero (p := p)
  unfold colInner
  rw [Fintype.sum_option]
  simp only [row_term]
  have h0 : conj (Φ p none (some x)) * Φ p none (some y) = 1 / p := by
    simp only [Φ, conj_ofReal]; exact sqrt_inv_sq
  rw [h0, ← Finset.mul_sum]
  have hQ := two_mul_sum_QR (p := p) (fun r => ψ p (r * (x - y)))
  simp only [zero_mul, AddChar.map_zero_eq_one] at hQ
  have hsum : ∑ r : QR p, ψ p (r.1 * (x - y)) =
      ((∑ r, ψ p (r * (x - y)) - 1) + ∑ r, χ p r * ψ p (r * (x - y))) / 2 := by
    rw [← hQ]; ring
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, sum_ψ_mul, if_pos (sub_self x)]
    simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one, sum_χ h4]
    field_simp; ring
  · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    rw [if_neg hxy, sum_ψ_mul, if_neg hne, sum_χ_ψ_mul hne]
    field_simp; ring

theorem colInner_none_none : colInner p none none = 1 := by
  unfold colInner; rw [Fintype.sum_option]; simp [Φ]

theorem colInner_none_some (x : ZMod p) :
    colInner p none (some x) = (((Real.sqrt p)⁻¹ : ℝ) : ℂ) := by
  unfold colInner; rw [Fintype.sum_option]; simp [Φ]

theorem colInner_some_none (x : ZMod p) :
    colInner p (some x) none = (((Real.sqrt p)⁻¹ : ℝ) : ℂ) := by
  unfold colInner; rw [Fintype.sum_option]; simp [Φ]

lemma χ_neg_one (h4 : p % 4 = 1) : χ p (-1) = 1 := by
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  have := (quadraticChar_one_iff_isSquare (F := ZMod p) (neg_ne_zero.2 one_ne_zero)).2 hsq
  simp [χ_apply, this]

/-- Gauss sum squared: g² = p for p ≡ 1 (mod 4). -/
theorem g_sq (h4 : p % 4 = 1) : g p ^ 2 = p := by
  have hne : χ p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).2 (quadraticChar_ne_one (ringChar_ne_two h4))
  have hq : (χ p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [gaussSum_sq hne hq (ZMod.isPrimitive_stdAddChar p), χ_neg_one h4, one_mul, ZMod.card]

/-- g = √p or g = -√p. -/
theorem g_eq_pm (h4 : p % 4 = 1) : g p = Real.sqrt p ∨ g p = -Real.sqrt p := by
  have h := g_sq h4
  have hs : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have : (g p - Real.sqrt p) * (g p + Real.sqrt p) = 0 := by
    have : (g p - Real.sqrt p) * (g p + Real.sqrt p) = g p ^ 2 - ((Real.sqrt p : ℝ) : ℂ) ^ 2 := by ring
    rw [this, h, hs, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact sub_eq_zero.1 h1
  · right; exact eq_neg_of_add_eq_zero_left h1

end PaleyFrame
