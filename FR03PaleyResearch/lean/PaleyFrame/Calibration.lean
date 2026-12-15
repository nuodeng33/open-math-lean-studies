/-
Calibration results (results.md, Theorem 3(a'), 3(b)) and the abstract reduction lemma.

* `condLE_of_gram_dev` : Gram deviation ≤ δ < 1 ⇒ κ₂ ≤ √((1+δ)/(1-δ)).
* `flat_bound` : if (Φ_p)_S and (Φ_p)_{nS} (n a non-residue) both have κ₂ ≤ C, then
    |∑_{x,y∈S} χ(x-y)| ≤ (1 - 1/C²) √p |S|.
* `FR03_imp_flat` : FR-03 implies the uniform flat bound above for all |S| ≤ ⌊c p^{1/2+ε}⌋.
* `FR03_imp_clique` : FR-03 implies (clique size - 1) ≤ (1 - 1/C²) √p in that range.
-/
import PaleyFrame.Gram
import PaleyFrame.Problem

open Complex Finset
open scoped ComplexConjugate

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- Abstract reduction: if ‖Mv‖² is within δ‖v‖² of ‖v‖² (δ < 1), then κ₂(M) ≤ √((1+δ)/(1-δ)). -/
theorem condLE_of_gram_dev {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (h : ∀ v, |sqNorm (M.mulVec v) - sqNorm v| ≤ δ * sqNorm v) :
    CondLE M (Real.sqrt ((1 + δ) / (1 - δ))) := by
  refine ⟨1 - δ, by linarith, fun v => ?_⟩
  have hv := abs_le.1 (h v)
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  rw [Real.sq_sqrt (div_nonneg (by linarith) h1.le)]
  rw [div_mul_cancel₀ _ h1.ne']
  constructor <;> linarith

variable {p : ℕ} [hp : Fact p.Prime]

/-- Quadratic-form identity: ‖Φ_S v‖² = ∑_{j,k} conj(v j) v k ⟨φ_j, φ_k⟩. -/
theorem sqNorm_colSub (S : Finset (Option (ZMod p))) (v : S → ℂ) :
    ((sqNorm ((colSub p S).mulVec v) : ℝ) : ℂ) =
      ∑ j : S, ∑ k : S, conj (v j) * v k * colInner p j.1 k.1 := by
  unfold sqNorm colInner colSub
  push_cast
  have e : ∀ i, ((Complex.normSq (∑ j : S, Φ p i j.1 * v j) : ℝ) : ℂ) =
      ∑ j : S, ∑ k : S, conj (Φ p i j.1) * conj (v j) * (Φ p i k.1 * v k) := by
    intro i; rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]; simp [map_mul]
  simp only [Matrix.mulVec, dotProduct, e]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Option (QR p))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Option (QR p))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Signed edge count T(S) = ∑_{x,y∈S} χ(x-y). -/
def TT (S : Finset (ZMod p)) : ℤ := ∑ x ∈ S, ∑ y ∈ S, quadraticChar (ZMod p) (x - y)

lemma sum_coe_map_some (S : Finset (ZMod p)) (f : Option (ZMod p) → ℂ) :
    ∑ j : (S.map (Function.Embedding.some)), f j.1 = ∑ x ∈ S, f (some x) := by
  rw [Finset.sum_coe_sort (S.map Function.Embedding.some) f, Finset.sum_map]; rfl

lemma double_sum_map_some (S : Finset (ZMod p)) (F : Option (ZMod p) → Option (ZMod p) → ℂ) :
    ∑ j : (S.map Function.Embedding.some), ∑ k : (S.map Function.Embedding.some), F j.1 k.1 =
      ∑ x ∈ S, ∑ y ∈ S, F (some x) (some y) :=
  calc _ = ∑ x ∈ S, ∑ k : (S.map Function.Embedding.some), F (some x) k.1 :=
        sum_coe_map_some S (fun j => ∑ k : (S.map Function.Embedding.some), F j k.1)
    _ = _ := Finset.sum_congr rfl fun x _ => sum_coe_map_some S (F (some x))

/-- ‖Φ_S 1‖² = |S| + g T(S) / p. -/
lemma sqNorm_ones (h4 : p % 4 = 1) (S : Finset (ZMod p)) :
    ((sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec (fun _ => 1)) : ℝ) : ℂ) =
      S.card + g p * (TT S : ℂ) / p := by
  rw [sqNorm_colSub, double_sum_map_some S (fun j k => conj (1 : ℂ) * 1 * colInner p j k)]
  simp only [map_one, one_mul, colInner_some_some h4]
  have : ∀ x y : ZMod p, (if x = y then (1 : ℂ) else g p * χ p (x - y) / p) =
      (if x = y then 1 else 0) + g p * χ p (x - y) / p := by
    intro x y; split_ifs with h
    · subst h; simp [χ_apply]
    · simp
  simp only [this, Finset.sum_add_distrib]
  rw [show (∑ x ∈ S, ∑ y ∈ S, if x = y then (1:ℂ) else 0) = S.card by simp [Finset.sum_ite_eq]]
  unfold TT
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, χ_apply]

/-- Single column: ‖Φ_S e_j‖² = 1. -/
lemma sqNorm_single (h4 : p % 4 = 1) (S : Finset (Option (ZMod p))) (j0 : S) :
    sqNorm ((colSub p S).mulVec (fun j => if j = j0 then 1 else 0)) = 1 := by
  have h := sqNorm_colSub S (fun j => if j = j0 then 1 else 0)
  simp only [apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have hd : colInner p j0.1 j0.1 = 1 := by
    rcases j0 with ⟨_ | x, _⟩
    · exact colInner_none_none
    · simpa using colInner_some_some h4 x x
  have h' : (∑ x : S, ∑ y : S, if x = j0 then (if y = j0 then colInner p x.1 y.1 else 0) else 0)
      = colInner p j0.1 j0.1 := by
    rw [Finset.sum_eq_single j0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h', hd] at h
  exact_mod_cast h

lemma sqNorm_single_vec (S : Finset (Option (ZMod p))) (j0 : S) :
    sqNorm (fun j : S => if j = j0 then (1 : ℂ) else 0) = 1 := by
  unfold sqNorm; simp [apply_ite Complex.normSq]

lemma sqNorm_ones_vec (S : Finset (ZMod p)) :
    sqNorm (fun _ : (S.map Function.Embedding.some) => (1 : ℂ)) = S.card := by
  unfold sqNorm; simp

/-- From κ₂ ≤ C: ‖Φ_S 1‖² ≥ |S| / C². -/
lemma lower_ones (h4 : p % 4 = 1) (S : Finset (ZMod p)) (hS : S.Nonempty) (C : ℝ)
    (hC : CondLE (colSub p (S.map Function.Embedding.some)) C) :
    (S.card : ℝ) / C ^ 2 ≤ sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec (fun _ => 1)) := by
  obtain ⟨a, ha, hv⟩ := hC
  obtain ⟨x0, hx0⟩ := hS
  let j0 : (S.map Function.Embedding.some) := ⟨some x0, Finset.mem_map_of_mem _ hx0⟩
  have hcol := (hv (fun j => if j = j0 then 1 else 0)).2
  rw [sqNorm_single h4, sqNorm_single_vec, mul_one] at hcol
  have hC2 : 0 < C ^ 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have hone := (hv (fun _ => 1)).1
  rw [sqNorm_ones_vec] at hone
  have : (S.card : ℝ) / C ^ 2 ≤ a * S.card := by
    rw [div_le_iff₀ hC2]; nlinarith [(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  linarith

lemma TT_dilate {n : ZMod p} (hn : quadraticChar (ZMod p) n = -1) (S : Finset (ZMod p)) :
    TT (S.image (fun x => n * x)) = - TT S := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have inj : Set.InjOn (fun x => n * x) (S : Set (ZMod p)) :=
    fun a _ b _ h => mul_left_cancel₀ hn0 h
  unfold TT
  rw [Finset.sum_image inj]
  simp_rw [Finset.sum_image inj]
  simp only [← mul_sub, map_mul, hn, neg_one_mul, Finset.sum_neg_distrib]

lemma card_dilate {n : ZMod p} (hn0 : n ≠ 0) (S : Finset (ZMod p)) :
    (S.image (fun x => n * x)).card = S.card :=
  Finset.card_image_of_injective _ (mul_right_injective₀ hn0)

/-- Real form of sqNorm_ones, with s = ±1 the sign of g. -/
lemma sqNorm_ones_real (h4 : p % 4 = 1) (S : Finset (ZMod p)) (s : ℝ)
    (hs : g p = ((s * Real.sqrt p : ℝ) : ℂ)) :
    sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec (fun _ => 1)) =
      S.card + s * Real.sqrt p * TT S / p := by
  have h := sqNorm_ones h4 S
  rw [hs] at h
  exact_mod_cast h

/-- **Theorem 3(a')**: bounded κ on S and on a non-residue dilate gives the flat bound. -/
theorem flat_bound (h4 : p % 4 = 1) (S : Finset (ZMod p)) (C : ℝ) {n : ZMod p}
    (hn : quadraticChar (ZMod p) n = -1)
    (hC : CondLE (colSub p (S.map Function.Embedding.some)) C)
    (hCn : CondLE (colSub p ((S.image (fun x => n * x)).map Function.Embedding.some)) C) :
    |(TT S : ℝ)| ≤ (1 - 1 / C ^ 2) * Real.sqrt p * S.card := by
  rcases S.eq_empty_or_nonempty with hE | hS
  · subst hE; simp [TT]
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hSn : (S.image (fun x => n * x)).Nonempty := hS.image _
  have l1 := lower_ones h4 S hS C hC
  have l2 := lower_ones h4 _ hSn C hCn
  rw [card_dilate hn0] at l2
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)
  have hpp : (p : ℝ) = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have key : ∀ s : ℝ, g p = ((s * Real.sqrt p : ℝ) : ℂ) → (s = 1 ∨ s = -1) →
      |(TT S : ℝ)| ≤ (1 - 1 / C ^ 2) * Real.sqrt p * S.card := by
    intro s hs hs1
    rw [sqNorm_ones_real h4 S s hs] at l1
    rw [sqNorm_ones_real h4 _ s hs, TT_dilate hn, card_dilate hn0] at l2
    have hq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have e1 : s * Real.sqrt p * (TT S : ℝ) / p = s * TT S / Real.sqrt p := by
      rw [div_eq_div_iff hp'.ne' hsp.ne']; linear_combination (s * (TT S : ℝ)) * hq
    have e2 : s * Real.sqrt p * ((-TT S : ℤ) : ℝ) / p = -(s * TT S / Real.sqrt p) := by
      push_cast; rw [show s * Real.sqrt p * -(TT S : ℝ) / p = -(s * Real.sqrt p * TT S / p) by ring, e1]
    rw [e1] at l1; rw [e2] at l2
    have hb : |s * (TT S : ℝ) / Real.sqrt p| ≤ (1 - 1 / C ^ 2) * S.card := by
      rw [abs_le]; constructor
      · have : (S.card : ℝ) / C ^ 2 = 1 / C ^ 2 * S.card := by ring
        linarith
      · have : (S.card : ℝ) / C ^ 2 = 1 / C ^ 2 * S.card := by ring
        linarith
    have habs : |s * (TT S : ℝ) / Real.sqrt p| = |(TT S : ℝ)| / Real.sqrt p := by
      rw [abs_div, abs_mul, abs_of_pos hsp]
      rcases hs1 with rfl | rfl <;> simp
    rw [habs, div_le_iff₀ hsp] at hb
    linarith
  rcases g_eq_pm h4 with h | h
  · exact key 1 (by rw [h]; simp) (Or.inl rfl)
  · exact key (-1) (by rw [h]; push_cast; ring) (Or.inr rfl)

/-- **FR-03 ⇒ uniform flat bound** (bounded-κ analogue of Satake 2024, Lemma 28). -/
theorem FR03_imp_flat (h : FR03) :
    ∃ ε c C : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p → p % 4 = 1 →
      ∀ S : Finset (ZMod p), (S.card : ℝ) ≤ ⌊c * (p : ℝ) ^ (1 / 2 + ε)⌋ →
        haveI : Fact p.Prime := ⟨hp⟩
        |(TT S : ℝ)| ≤ (1 - 1 / C ^ 2) * Real.sqrt p * S.card := by
  obtain ⟨ε, c, C, hε, hε2, hc, p₀, H⟩ := h
  refine ⟨ε, c, C, hε, hε2, hc, p₀, fun p hp hp0 h4 S hcard => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  rcases S.eq_empty_or_nonempty with hE | hS
  · subst hE; simp [TT]
  have hF : ringChar (ZMod p) ≠ 2 := ringChar_ne_two h4
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  apply flat_bound h4 S C hn
  · apply H p hp hp0 h4
    · simp only [Finset.card_map]; exact hS.card_pos
    · simpa using hcard
  · apply H p hp hp0 h4
    · simp only [Finset.card_map, card_dilate hn0]; exact hS.card_pos
    · simpa [card_dilate hn0] using hcard

/-- **FR-03 ⇒ clique bound** in the range of the conjecture (no improvement on Hanson–Petridis
unless 1 - 1/C² < 1/√2; see results.md `3). -/
theorem FR03_imp_clique (h : FR03) :
    ∃ ε c C : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p → p % 4 = 1 →
      ∀ S : Finset (ZMod p), (S.card : ℝ) ≤ ⌊c * (p : ℝ) ^ (1 / 2 + ε)⌋ →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x - y)) → S.Nonempty →
        ((S.card : ℝ) - 1) ≤ (1 - 1 / C ^ 2) * Real.sqrt p := by
  obtain ⟨ε, c, C, hε, hε2, hc, p₀, H⟩ := FR03_imp_flat h
  refine ⟨ε, c, C, hε, hε2, hc, p₀, fun p hp hp0 h4 S hcard hcl hS => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hb := H p hp hp0 h4 S hcard
  have hT : (TT S : ℝ) = S.card * (S.card - 1) := by
    have : TT S = ∑ x ∈ S, ((S.card : ℤ) - 1) := by
      unfold TT
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.add_sum_erase _ _ hx, sub_self, quadraticChar_zero, zero_add]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
      · simp [Finset.card_erase_of_mem hx]
        rw [Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩)]; simp
      · intro y hy
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        exact (quadraticChar_one_iff_isSquare (sub_ne_zero.2 hyx.symm)).2
          (hcl x hx y (Finset.mem_of_mem_erase hy) hyx.symm)
    rw [this]; simp; ring
  rw [hT, abs_of_nonneg (by
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      nlinarith)] at hb
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  nlinarith
end PaleyFrame
