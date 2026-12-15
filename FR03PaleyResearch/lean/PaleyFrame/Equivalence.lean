/-
Round 2: FR-03 is equivalent (on finite column sets) to a uniform real quadratic-form bound
for the ±1 matrix A_S = (χ(x-y))_{x,y∈S}.

* `real_form_of_condLE` : κ₂ ≤ C on (Φ_p)_S and on (Φ_p)_{nS} (n a non-residue) gives
    |fᵀ A_S f| ≤ (1 - 1/C²) √p ‖f‖²   for every real f.
  (Generalises `flat_bound`, which is the case f = 1_S.)
* `FR03_imp_realForm` : FR03 ⇒ RealFormBound.
* `realForm_imp_FR03fin` : RealFormBound ⇒ FR03 restricted to finite column sets (no ∞ column).
-/
import PaleyFrame.ProgressionPlus

open Complex Finset
open scoped ComplexConjugate

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- Uniform real quadratic-form bound with constant θ < 1 in the FR-03 range. -/
def RealFormBound : Prop :=
  ∃ ε c θ : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧ ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime,
    p₀ ≤ p → p % 4 = 1 → ∀ S : Finset (ZMod p), (S.card : ℝ) ≤ ⌊c * (p : ℝ) ^ (1 / 2 + ε)⌋ →
      haveI : Fact p.Prime := ⟨hp⟩
      ∀ f : ZMod p → ℝ, |Qf S f| ≤ θ * Real.sqrt p * n2 S f

/-- FR-03 restricted to finite column sets (the ∞ column excluded). -/
def FR03fin : Prop :=
  ∃ ε c C : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p → p % 4 = 1 →
    ∀ S : Finset (ZMod p), 1 ≤ S.card →
      (S.card : ℝ) ≤ ⌊c * (p : ℝ) ^ (1 / 2 + ε)⌋ →
        haveI : Fact p.Prime := ⟨hp⟩
        CondLE (colSub p (S.map Function.Embedding.some)) C

theorem FR03_imp_FR03fin (h : FR03) : FR03fin := by
  obtain ⟨ε, c, C, hε, hε2, hc, p₀, H⟩ := h
  refine ⟨ε, c, C, hε, hε2, hc, p₀, fun p hp hp0 h4 S h1 hcard => ?_⟩
  exact H p hp hp0 h4 _ (by simpa using h1) (by simpa using hcard)

variable {p : ℕ} [hp : Fact p.Prime]

/-- The column vector with entries f x on the columns `some x`, x ∈ S. -/
noncomputable def vf (S : Finset (ZMod p)) (f : ZMod p → ℝ) :
    (S.map Function.Embedding.some) → ℂ :=
  fun j => ((j.1.elim 0 f : ℝ) : ℂ)

lemma sqNorm_vf (S : Finset (ZMod p)) (f : ZMod p → ℝ) : sqNorm (vf S f) = n2 S f := by
  unfold sqNorm n2 vf
  rw [Finset.sum_coe_sort (S.map Function.Embedding.some)
    (fun o => Complex.normSq ((o.elim 0 f : ℝ) : ℂ)), Finset.sum_map]
  refine sum_congr rfl fun x _ => ?_
  simp [Complex.normSq_ofReal, sq]

lemma sqNorm_colSub_vf (h4 : p % 4 = 1) (S : Finset (ZMod p)) (f : ZMod p → ℝ) :
    ((sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec (vf S f)) : ℝ) : ℂ) =
      ((n2 S f : ℝ) : ℂ) + g p / p * ((Qf S f : ℝ) : ℂ) := by
  rw [sqNorm_colSub]
  simp only [vf]
  rw [double_sum_map_some S (fun j k => conj ((j.elim 0 f : ℝ) : ℂ) * ((k.elim 0 f : ℝ) : ℂ) *
    colInner p j k)]
  simp only [Option.elim_some, colInner_some_some h4]
  have e : ∀ x y : ZMod p, conj ((f x : ℝ) : ℂ) * ((f y : ℝ) : ℂ) *
      (if x = y then (1 : ℂ) else g p * χ p (x - y) / p) =
      (if x = y then ((f x ^ 2 : ℝ) : ℂ) else 0) + g p / p * ((f x * f y * χr (x - y) : ℝ) : ℂ) := by
    intro x y
    split_ifs with h
    · subst h; simp [χr, sq]
    · simp only [Complex.conj_ofReal, χ_eq_ofReal]; push_cast; ring
  simp only [e, sum_add_distrib, ← mul_sum]
  unfold n2 Qf
  push_cast
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq S x (fun _ => ((f x : ℂ) ^ 2)), if_pos hx]

lemma sqNorm_colSub_vf_real (h4 : p % 4 = 1) (S : Finset (ZMod p)) (f : ZMod p → ℝ) (s : ℝ)
    (hs : g p = ((s * Real.sqrt p : ℝ) : ℂ)) :
    sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec (vf S f)) =
      n2 S f + s * Qf S f / Real.sqrt p := by
  have h := sqNorm_colSub_vf h4 S f
  rw [hs] at h
  have h' : sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec (vf S f)) =
      n2 S f + s * Real.sqrt p / p * Qf S f := by exact_mod_cast h
  rw [h']
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)
  have hq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff hp'.ne' hsp.ne']
  linear_combination (s * Qf S f) * hq

lemma Qf_dilate {n : ZMod p} (hn : quadraticChar (ZMod p) n = -1) (S : Finset (ZMod p))
    (f : ZMod p → ℝ) : Qf (S.image (fun x => n * x)) (fun y => f (n⁻¹ * y)) = - Qf S f := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have inj : Set.InjOn (fun x => n * x) (S : Set (ZMod p)) :=
    fun a _ b _ h => mul_left_cancel₀ hn0 h
  unfold Qf
  rw [Finset.sum_image inj]
  simp_rw [Finset.sum_image inj]
  simp only [← mul_sub, inv_mul_cancel_left₀ hn0, χr, map_mul, hn]
  push_cast
  simp [Finset.sum_neg_distrib]

lemma n2_dilate {n : ZMod p} (hn0 : n ≠ 0) (S : Finset (ZMod p)) (f : ZMod p → ℝ) :
    n2 (S.image (fun x => n * x)) (fun y => f (n⁻¹ * y)) = n2 S f := by
  have inj : Set.InjOn (fun x => n * x) (S : Set (ZMod p)) :=
    fun a _ b _ h => mul_left_cancel₀ hn0 h
  unfold n2
  rw [Finset.sum_image inj]
  simp only [inv_mul_cancel_left₀ hn0]

/-- One-sided bound from κ₂ ≤ C. -/
lemma one_side (h4 : p % 4 = 1) (S : Finset (ZMod p)) (C : ℝ)
    (hC : CondLE (colSub p (S.map Function.Embedding.some)) C) (s : ℝ)
    (hs : g p = ((s * Real.sqrt p : ℝ) : ℂ)) (f : ZMod p → ℝ) :
    (1 / C ^ 2 - 1) * n2 S f ≤ s * Qf S f / Real.sqrt p := by
  rcases S.eq_empty_or_nonempty with hE | hS
  · subst hE; simp [Qf, n2]
  obtain ⟨a, ha, hv⟩ := hC
  obtain ⟨x0, hx0⟩ := hS
  let j0 : (S.map Function.Embedding.some) := ⟨some x0, Finset.mem_map_of_mem _ hx0⟩
  have hcol := (hv (fun j => if j = j0 then 1 else 0)).2
  rw [sqNorm_single h4, sqNorm_single_vec, mul_one] at hcol
  have hC2 : 0 < C ^ 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have hfv := (hv (vf S f)).1
  rw [sqNorm_vf, sqNorm_colSub_vf_real h4 S f s hs] at hfv
  have hn2 := n2_nonneg S f
  have ha' : 1 / C ^ 2 ≤ a := by rw [div_le_iff₀ hC2]; linarith
  nlinarith [mul_le_mul_of_nonneg_right ha' hn2]

/-- **κ₂ ≤ C on S and on a non-residue dilate ⇒ |fᵀA_S f| ≤ (1-1/C²)√p‖f‖² for all real f.** -/
theorem real_form_of_condLE (h4 : p % 4 = 1) (S : Finset (ZMod p)) (C : ℝ) {n : ZMod p}
    (hn : quadraticChar (ZMod p) n = -1)
    (hC : CondLE (colSub p (S.map Function.Embedding.some)) C)
    (hCn : CondLE (colSub p ((S.image (fun x => n * x)).map Function.Embedding.some)) C)
    (f : ZMod p → ℝ) :
    |Qf S f| ≤ (1 - 1 / C ^ 2) * Real.sqrt p * n2 S f := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)
  have key : ∀ s : ℝ, g p = ((s * Real.sqrt p : ℝ) : ℂ) → (s = 1 ∨ s = -1) →
      |Qf S f| ≤ (1 - 1 / C ^ 2) * Real.sqrt p * n2 S f := by
    intro s hs hs1
    have l1 := one_side h4 S C hC s hs f
    have l2 := one_side h4 _ C hCn s hs (fun y => f (n⁻¹ * y))
    rw [Qf_dilate hn, n2_dilate hn0] at l2
    have hb : |s * Qf S f / Real.sqrt p| ≤ (1 - 1 / C ^ 2) * n2 S f := by
      rw [abs_le]; constructor
      · linarith
      · have : s * -Qf S f / Real.sqrt p = -(s * Qf S f / Real.sqrt p) := by ring
        linarith
    have habs : |s * Qf S f / Real.sqrt p| = |Qf S f| / Real.sqrt p := by
      rw [abs_div, abs_mul, abs_of_pos hsp]
      rcases hs1 with rfl | rfl <;> simp
    rw [habs, div_le_iff₀ hsp] at hb
    linarith
  rcases g_eq_pm h4 with h | h
  · exact key 1 (by rw [h]; simp) (Or.inl rfl)
  · exact key (-1) (by rw [h]; push_cast; ring) (Or.inr rfl)

/-- κ₂ ≤ C on a nonempty finite column set forces C² ≥ 1. -/
lemma one_le_C_sq (h4 : p % 4 = 1) (S : Finset (ZMod p)) (hS : S.Nonempty) (C : ℝ)
    (hC : CondLE (colSub p (S.map Function.Embedding.some)) C) : 1 ≤ C ^ 2 := by
  obtain ⟨a, ha, hv⟩ := hC
  obtain ⟨x0, hx0⟩ := hS
  let j0 : (S.map Function.Embedding.some) := ⟨some x0, Finset.mem_map_of_mem _ hx0⟩
  have h1 := hv (fun j => if j = j0 then 1 else 0)
  rw [sqNorm_single h4, sqNorm_single_vec, mul_one, mul_one] at h1
  nlinarith [sq_nonneg C, h1.1, h1.2]

/-- **FR03 ⇒ RealFormBound** (with θ = 1 - 1/max(C²,1)). -/
theorem FR03_imp_realForm (h : FR03) : RealFormBound := by
  obtain ⟨ε, c, C, hε, hε2, hc, p₀, H⟩ := h
  have hM : (1 : ℝ) ≤ max (C ^ 2) 1 := le_max_right _ _
  refine ⟨ε, c, 1 - 1 / max (C ^ 2) 1, hε, hε2, hc, ?_, ?_, p₀, fun p hp hp0 h4 S hcard => ?_⟩
  · have : 1 / max (C ^ 2) 1 ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
    linarith
  · have : 0 < 1 / max (C ^ 2) 1 := by positivity
    linarith
  haveI : Fact p.Prime := ⟨hp⟩
  intro f
  rcases S.eq_empty_or_nonempty with hE | hS
  · subst hE; simp [Qf, n2]
  have hF : ringChar (ZMod p) ≠ 2 := ringChar_ne_two h4
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hC1 : CondLE (colSub p (S.map Function.Embedding.some)) C := by
    apply H p hp hp0 h4
    · simp only [Finset.card_map]; exact hS.card_pos
    · simpa using hcard
  have hC2 : CondLE (colSub p ((S.image (fun x => n * x)).map Function.Embedding.some)) C := by
    apply H p hp hp0 h4
    · simp only [Finset.card_map, card_dilate hn0]; exact hS.card_pos
    · simpa [card_dilate hn0] using hcard
  rw [max_eq_left (one_le_C_sq h4 S hS C hC1)]
  exact real_form_of_condLE h4 S C hn hC1 hC2 f

/-- **RealFormBound ⇒ FR03 on finite column sets**, with C = √((1+θ)/(1-θ)). -/
theorem realForm_imp_FR03fin (h : RealFormBound) : FR03fin := by
  obtain ⟨ε, c, θ, hε, hε2, hc, hθ0, hθ1, p₀, H⟩ := h
  refine ⟨ε, c, Real.sqrt ((1 + θ) / (1 - θ)), hε, hε2, hc, p₀,
    fun p hp hp0 h4 S _ hcard => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hH := H p hp hp0 h4 S hcard
  have := condLE_of_real_form h4 S (θ * Real.sqrt p) (by positivity)
    (by nlinarith) hH
  rwa [mul_div_assoc, div_self hsp.ne', mul_one] at this

/-- **FR03fin ⇒ RealFormBound** (same proof; only finite column sets are used). -/
theorem FR03fin_imp_realForm (h : FR03fin) : RealFormBound := by
  obtain ⟨ε, c, C, hε, hε2, hc, p₀, H⟩ := h
  have hM : (1 : ℝ) ≤ max (C ^ 2) 1 := le_max_right _ _
  refine ⟨ε, c, 1 - 1 / max (C ^ 2) 1, hε, hε2, hc, ?_, ?_, p₀, fun p hp hp0 h4 S hcard => ?_⟩
  · have : 1 / max (C ^ 2) 1 ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
    linarith
  · have : 0 < 1 / max (C ^ 2) 1 := by positivity
    linarith
  haveI : Fact p.Prime := ⟨hp⟩
  intro f
  rcases S.eq_empty_or_nonempty with hE | hS
  · subst hE; simp [Qf, n2]
  have hF : ringChar (ZMod p) ≠ 2 := ringChar_ne_two h4
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hC1 := H p hp hp0 h4 S hS.card_pos hcard
  have hC2 := H p hp hp0 h4 (S.image (fun x => n * x))
    (by rw [card_dilate hn0]; exact hS.card_pos) (by rw [card_dilate hn0]; exact hcard)
  rw [max_eq_left (one_le_C_sq h4 S hS C hC1)]
  exact real_form_of_condLE h4 S C hn hC1 hC2 f

/-- **Exact equivalence on finite column sets.** -/
theorem FR03fin_iff_realForm : FR03fin ↔ RealFormBound :=
  ⟨FR03fin_imp_realForm, realForm_imp_FR03fin⟩

end PaleyFrame
