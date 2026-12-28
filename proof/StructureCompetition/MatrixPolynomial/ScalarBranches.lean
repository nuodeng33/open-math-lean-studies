module

public import StructureCompetition.MatrixPolynomial.MultisetCounting
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar Odd-Degree Polynomial Branches and Sharp Degree Bound

Formalizes the scalar polynomial theory of `StructureCompetition/MATRIX-POLYNOMIAL.md`
(§1, §3, §4):
- Real polynomials of positive odd degree with positive leading coefficient:
  limits at `±∞`, surjectivity, and strictness/finiteness of local extrema.
- Decomposition of `ℝ` by the `2a ≤ D - 1` sorted strict local extrema into
  `s = 2a + 1` open intervals `I_0, ..., I_{2a}` on which `p` is alternatingly
  strictly increasing and strictly decreasing, with continuous local inverses.
- Closed ranges `closedRange p k : ClosedInterval` and proof that the `a + 1`
  increasing branches cover `ℝ`, giving `τ(p) ≤ a + 1 ≤ (D + 1) / 2` and
  `Nat.choose (n + τ(p) - 1) n ≤ Nat.choose (n + (D - 1) / 2) n`.
- Cubic model (§4): `p(u) = u^3 - 3 a^2 u` (`a > 0`) has `τ = 2` and `u^3` has `τ = 1`.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Polynomial Set Filter Topology Finset

/-- A real polynomial of positive odd degree with positive leading coefficient. -/
structure OddPosLeadPoly where
  p : ℝ[X]
  odd_deg : Odd p.natDegree
  pos_lead : 0 < p.leadingCoeff

namespace OddPosLeadPoly

lemma degree_pos (P : OddPosLeadPoly) : 0 < P.p.natDegree := by
  exact P.odd_deg.pos

lemma ne_zero (P : OddPosLeadPoly) : P.p ≠ 0 := by
  intro h
  have := P.pos_lead
  simp [h] at this

lemma tendsto_atTop (P : OddPosLeadPoly) :
    Tendsto (fun x => P.p.eval x) atTop atTop :=
  Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [Polynomial.degree_eq_natDegree P.ne_zero]; exact_mod_cast P.degree_pos)
    (le_of_lt P.pos_lead)

lemma tendsto_atBot (P : OddPosLeadPoly) :
    Tendsto (fun x => P.p.eval x) atBot atBot := by
  let q : ℝ[X] := P.p.comp (-X)
  have hq_deg : q.natDegree = P.p.natDegree := by
    simp [q, Polynomial.natDegree_comp]
  have hq_lead : q.leadingCoeff = -P.p.leadingCoeff := by
    have h1 : q.leadingCoeff = P.p.leadingCoeff * (-1 : ℝ) ^ P.p.natDegree := by
      simp [q, Polynomial.leadingCoeff_comp]
    rw [h1, P.odd_deg.neg_one_pow, mul_neg, mul_one]
  have hq_ne : q ≠ 0 := by
    intro h; rw [h] at hq_lead; simp at hq_lead; exact P.ne_zero hq_lead
  have hq_bot : Tendsto (fun x => q.eval x) atTop atBot :=
    Polynomial.tendsto_atBot_of_leadingCoeff_nonpos
      (by rw [Polynomial.degree_eq_natDegree hq_ne, hq_deg]; exact_mod_cast P.degree_pos)
      (by linarith [P.pos_lead])
  have hcomp : (fun x : ℝ => P.p.eval x) = (fun x => q.eval (-x)) := by
    ext x; simp [q, Polynomial.eval_comp]
  rw [hcomp]
  exact hq_bot.comp tendsto_neg_atBot_atTop

lemma eval_surjective (P : OddPosLeadPoly) : Function.Surjective P.p.eval := by
  intro y
  obtain ⟨b, hb⟩ := (tendsto_atTop_atTop.mp P.tendsto_atTop) y
  obtain ⟨a, ha⟩ := (tendsto_atBot_atBot.mp P.tendsto_atBot) y
  have hya : P.p.eval a ≤ y := ha a le_rfl
  have hyb : y ≤ P.p.eval b := hb b le_rfl
  by_cases hab : a ≤ b
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab P.p.continuous.continuousOn ⟨hya, hyb⟩
    exact ⟨x, hx⟩
  · push Not at hab
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (le_of_lt hab) P.p.continuous.continuousOn ⟨hya, hyb⟩
    exact ⟨x, hx⟩

/-- Every local extremum of `P.p` is a root of `P.p.derivative`. -/
lemma deriv_eq_zero_of_isLocalExtr (P : OddPosLeadPoly) {c : ℝ}
    (hc : IsLocalExtr P.p.eval c) : P.p.derivative.eval c = 0 :=
  hc.hasDerivAt_eq_zero (P.p.hasDerivAt c)

lemma deriv_ne_zero (P : OddPosLeadPoly) : P.p.derivative ≠ 0 := by
  intro h
  have hdeg : P.p.natDegree = 0 := Polynomial.derivative_eq_zero.mp h
  exact Nat.ne_of_gt P.degree_pos hdeg

/-- The set of local extrema of `P.p` is finite (a subset of the roots of `P.p.derivative`). -/
lemma finite_localExtr (P : OddPosLeadPoly) :
    { c : ℝ | IsLocalExtr P.p.eval c }.Finite := by
  have hsub : { c : ℝ | IsLocalExtr P.p.eval c } ⊆ (P.p.derivative.roots.toFinset : Set ℝ) := by
    intro c hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots P.deriv_ne_zero]
    exact P.deriv_eq_zero_of_isLocalExtr hc
  exact (Finset.finite_toSet _).subset hsub

/-- The finite set of all local extrema of `P.p`. -/
noncomputable def extrFinset (P : OddPosLeadPoly) : Finset ℝ :=
  P.finite_localExtr.toFinset

@[simp]
lemma mem_extrFinset (P : OddPosLeadPoly) {c : ℝ} :
    c ∈ P.extrFinset ↔ IsLocalExtr P.p.eval c :=
  Set.Finite.mem_toFinset P.finite_localExtr

lemma card_extrFinset_le (P : OddPosLeadPoly) :
    P.extrFinset.card ≤ P.p.natDegree - 1 := by
  have hsub : P.extrFinset ⊆ P.p.derivative.roots.toFinset := by
    intro c hc
    rw [mem_extrFinset] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots P.deriv_ne_zero]
    exact P.deriv_eq_zero_of_isLocalExtr hc
  calc P.extrFinset.card
      ≤ P.p.derivative.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.p.derivative.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.p.derivative.natDegree := Polynomial.card_roots' _
    _ ≤ P.p.natDegree - 1 := Polynomial.natDegree_derivative_le _

/-- Number of strict local extrema of `P.p`. -/
noncomputable def numExtr (P : OddPosLeadPoly) : ℕ := P.extrFinset.card

/-- The sorted strict local extrema `c_0 < c_1 < ... < c_{m-1}`. -/
noncomputable def extrPt (P : OddPosLeadPoly) : Fin P.numExtr ↪o ℝ :=
  P.extrFinset.orderEmbOfFin rfl

lemma extrPt_strictMono (P : OddPosLeadPoly) : StrictMono P.extrPt :=
  P.extrPt.strictMono

lemma extrPt_mem (P : OddPosLeadPoly) (j : Fin P.numExtr) :
    IsLocalExtr P.p.eval (P.extrPt j) :=
  (P.mem_extrFinset).mp (Finset.orderEmbOfFin_mem P.extrFinset rfl j)

lemma mem_range_extrPt (P : OddPosLeadPoly) {c : ℝ} :
    c ∈ Set.range P.extrPt ↔ IsLocalExtr P.p.eval c := by
  change c ∈ Set.range (P.extrFinset.orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin, Finset.mem_coe, P.mem_extrFinset]

/-- The `k`-th open interval `I_k` (`k : Fin (P.numExtr + 1)`) separated by the
strict local extrema of `P.p`. -/
noncomputable def openInterval (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) : Set ℝ :=
  let lo : EReal := if h : 0 < k.1 then ((P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩ : ℝ) : EReal) else ⊥
  let hi : EReal := if h : k.1 < P.numExtr then ((P.extrPt ⟨k.1, h⟩ : ℝ) : EReal) else ⊤
  { x : ℝ | lo < (x : EReal) ∧ (x : EReal) < hi }

lemma isOpen_openInterval (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    IsOpen (P.openInterval k) := by
  unfold openInterval
  dsimp only
  have h1 : IsOpen { x : ℝ |
      (if h : 0 < k.1 then ((P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩ : ℝ) : EReal) else ⊥) < (x : EReal) } := by
    split_ifs with h
    · have : { x : ℝ | ((P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩ : ℝ) : EReal) < (x : EReal) } =
          Set.Ioi (P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩) := by
        ext x; simp [EReal.coe_lt_coe_iff]
      rw [this]; exact isOpen_Ioi
    · have : { x : ℝ | (⊥ : EReal) < (x : EReal) } = Set.univ := by
        ext x; simp [EReal.bot_lt_coe]
      rw [this]; exact isOpen_univ
  have h2 : IsOpen { x : ℝ |
      (x : EReal) < (if h : k.1 < P.numExtr then ((P.extrPt ⟨k.1, h⟩ : ℝ) : EReal) else ⊤) } := by
    split_ifs with h
    · have : { x : ℝ | (x : EReal) < ((P.extrPt ⟨k.1, h⟩ : ℝ) : EReal) } =
          Set.Iio (P.extrPt ⟨k.1, h⟩) := by
        ext x; simp [EReal.coe_lt_coe_iff]
      rw [this]; exact isOpen_Iio
    · have : { x : ℝ | (x : EReal) < (⊤ : EReal) } = Set.univ := by
        ext x; simp [EReal.coe_lt_top]
      rw [this]; exact isOpen_univ
  exact h1.inter h2

lemma isOrdConnected_openInterval (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    Set.OrdConnected (P.openInterval k) := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr hz.1),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2) hy.2⟩

lemma openInterval_nonempty (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    (P.openInterval k).Nonempty := by
  unfold openInterval
  dsimp only
  by_cases h0 : 0 < k.1
  · by_cases h1 : k.1 < P.numExtr
    · let a := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
      let b := P.extrPt ⟨k.1, h1⟩
      have hab : a < b := P.extrPt_strictMono (Fin.mk_lt_mk.mpr (by omega))
      refine ⟨(a + b) / 2, ?_, ?_⟩
      · rw [dite_eq_left h0, EReal.coe_lt_coe_iff]; linarith
      · rw [dite_eq_left h1, EReal.coe_lt_coe_iff]; linarith
    · let a := P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩
      refine ⟨a + 1, ?_, ?_⟩
      · rw [dite_eq_left h0, EReal.coe_lt_coe_iff]; linarith
      · rw [dite_eq_right h1]; exact EReal.coe_lt_top _
  · by_cases h1 : k.1 < P.numExtr
    · let b := P.extrPt ⟨k.1, h1⟩
      refine ⟨b - 1, ?_, ?_⟩
      · rw [dite_eq_right h0]; exact EReal.bot_lt_coe _
      · rw [dite_eq_left h1, EReal.coe_lt_coe_iff]; linarith
    · refine ⟨0, ?_, ?_⟩
      · rw [dite_eq_right h0]; exact EReal.bot_lt_coe _
      · rw [dite_eq_right h1]; exact EReal.coe_lt_top _

lemma no_localExtr_in_openInterval (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1))
    {x : ℝ} (hx : x ∈ P.openInterval k) : ¬ IsLocalExtr P.p.eval x := by
  intro hextr
  rw [← P.mem_range_extrPt] at hextr
  obtain ⟨j, rfl⟩ := hextr
  unfold openInterval at hx
  dsimp only at hx
  rcases hx with ⟨hlo, hhi⟩
  by_cases hjk : j.1 < k.1
  · have h0 : 0 < k.1 := by omega
    rw [dite_eq_left h0, EReal.coe_lt_coe_iff] at hlo
    have hle : P.extrPt j ≤ P.extrPt ⟨k.1 - 1, by have := k.2; omega⟩ :=
      P.extrPt.monotone (Fin.mk_le_mk.mpr (by omega))
    exact not_lt_of_ge hle hlo
  · have h1 : k.1 < P.numExtr := by have := j.2; omega
    rw [dite_eq_left h1, EReal.coe_lt_coe_iff] at hhi
    have hle : P.extrPt ⟨k.1, h1⟩ ≤ P.extrPt j :=
      P.extrPt.monotone (Fin.mk_le_mk.mpr (by omega))
    exact not_lt_of_ge hle hhi

/-- Every point of `ℝ` that is not a local extremum lies in a unique open interval `I_k`. -/
lemma mem_openInterval_of_not_localExtr (P : OddPosLeadPoly) {x : ℝ}
    (hx : ¬ IsLocalExtr P.p.eval x) : ∃! k : Fin (P.numExtr + 1), x ∈ P.openInterval k := by
  classical
  let s := Finset.univ.filter fun j : Fin P.numExtr => P.extrPt j < x
  let k : Fin (P.numExtr + 1) := ⟨s.card, Nat.lt_succ_of_le (by
    calc s.card ≤ (Finset.univ : Finset (Fin P.numExtr)).card := Finset.card_filter_le _ _
      _ = P.numExtr := Fintype.card_fin _)⟩
  have hmem_s : ∀ j : Fin P.numExtr, P.extrPt j < x ↔ j.1 < k.1 := by
    intro j
    have hs_eq : s = Finset.univ.filter (fun i : Fin P.numExtr => i.1 < k.1) := by
      have hdown : ∀ a b : Fin P.numExtr, a ≤ b → b ∈ s → a ∈ s := by
        intro a b hab hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (P.extrPt.monotone hab) hb.2⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have hsub : Finset.Iic i ⊆ s := fun a ha =>
          hdown a i (Finset.mem_Iic.mp ha) hi
        have hle := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hle
        exact hle
      · intro hik
        by_contra hni
        have hsub : s ⊆ Finset.Iio i := by
          intro a ha
          rw [Finset.mem_Iio]
          by_contra hge
          push Not at hge
          exact hni (hdown i a hge ha)
        have hle := Finset.card_le_card hsub
        rw [Fin.card_Iio] at hle
        change i.1 < s.card at hik
        omega
    have hiff : j ∈ s ↔ j.1 < k.1 := by
      rw [hs_eq]; simp
    simpa [s] using hiff
  have hxk : x ∈ P.openInterval k := by
    unfold openInterval
    dsimp only
    constructor
    · split_ifs with h0
      · rw [EReal.coe_lt_coe_iff]
        exact (hmem_s ⟨k.1 - 1, by have := k.2; omega⟩).mpr (by change k.1 - 1 < k.1; omega)
      · exact EReal.bot_lt_coe _
    · split_ifs with h1
      · rw [EReal.coe_lt_coe_iff]
        have hnotlt : ¬ P.extrPt ⟨k.1, h1⟩ < x := by
          intro hlt; have := (hmem_s ⟨k.1, h1⟩).mp hlt; simp at this
        have hne : P.extrPt ⟨k.1, h1⟩ ≠ x := by
          intro heq; apply hx; rw [← heq]; exact P.extrPt_mem _
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      · exact EReal.coe_lt_top _
  have hdisj : ∀ (k₁ k₂ : Fin (P.numExtr + 1)), k₁ < k₂ →
      x ∈ P.openInterval k₁ → x ∈ P.openInterval k₂ → False := by
    intro k₁ k₂ hlt hx₁ hx₂
    have hk_lt : k₁.1 < P.numExtr := by have := k₂.2; omega
    have h0' : 0 < k₂.1 := by omega
    unfold openInterval at hx₁ hx₂
    dsimp only at hx₁ hx₂
    have hx1 : (x : EReal) < ((P.extrPt ⟨k₁.1, hk_lt⟩ : ℝ) : EReal) := by
      have := hx₁.2; rwa [dite_eq_left hk_lt] at this
    have hx2 : ((P.extrPt ⟨k₂.1 - 1, by have := k₂.2; omega⟩ : ℝ) : EReal) < (x : EReal) := by
      have := hx₂.1; rwa [dite_eq_left h0'] at this
    rw [EReal.coe_lt_coe_iff] at hx1 hx2
    have hle : P.extrPt ⟨k₁.1, hk_lt⟩ ≤ P.extrPt ⟨k₂.1 - 1, by have := k₂.2; omega⟩ :=
      P.extrPt.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  refine ⟨k, hxk, fun k' hk' => ?_⟩
  rcases lt_trichotomy k' k with hlt | heq | hgt
  · exact absurd (hdisj k' k hlt hk' hxk) id
  · exact heq
  · exact absurd (hdisj k k' hgt hxk hk') id

/-- A continuous injective function on an interval is strictly monotone or strictly antitone. -/
private lemma strictMonoOn_or_strictAntiOn_of_injOn {f : ℝ → ℝ} {U : Set ℝ}
    (hf : Continuous f) (hU : Set.OrdConnected U) (hinj : Set.InjOn f U) :
    StrictMonoOn f U ∨ StrictAntiOn f U := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotM, hnotA⟩
  -- Not StrictMonoOn => ∃ a < b in U with f b ≤ f a, hence f b < f a by injectivity
  have hexDec : ∃ a ∈ U, ∃ b ∈ U, a < b ∧ f b < f a := by
    unfold StrictMonoOn at hnotM
    push Not at hnotM
    obtain ⟨a, ha, b, hb, hab, hle⟩ := hnotM
    exact ⟨a, ha, b, hb, hab, lt_of_le_of_ne hle (fun h => ne_of_lt hab (hinj hb ha h).symm)⟩
  -- Not StrictAntiOn => ∃ c < d in U with f c < f d
  have hexInc : ∃ c ∈ U, ∃ d ∈ U, c < d ∧ f c < f d := by
    unfold StrictAntiOn at hnotA
    push Not at hnotA
    obtain ⟨c, hc, d, hd, hcd, hle⟩ := hnotA
    exact ⟨c, hc, d, hd, hcd, lt_of_le_of_ne hle (fun h => ne_of_lt hcd (hinj hc hd h))⟩
  obtain ⟨a, ha, b, hb, hab, hfab⟩ := hexDec
  obtain ⟨c, hc, d, hd, hcd, hfcd⟩ := hexInc
  -- Consider g(t) = f((1 - t) a + t c) - f((1 - t) b + t d) on [0, 1]!
  -- For every t ∈ [0, 1], x(t) = (1-t)a + tc < (1-t)b + td = y(t) and both lie in U!
  -- At t = 0: g(0) = f(a) - f(b) > 0; at t = 1: g(1) = f(c) - f(d) < 0.
  -- By IVT, ∃ t ∈ [0, 1] with g(t) = 0, i.e., f(x(t)) = f(y(t)) with x(t) < y(t), contradicting hinj!
  let x : ℝ → ℝ := fun t => (1 - t) * a + t * c
  let y : ℝ → ℝ := fun t => (1 - t) * b + t * d
  let g : ℝ → ℝ := fun t => f (x t) - f (y t)
  have hg_cont : Continuous g :=
    (hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))
  have hg0 : 0 < g 0 := by simp [g, x, y]; linarith
  have hg1 : g 1 < 0 := by simp [g, x, y]; linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hg_cont.continuousOn ⟨le_of_lt hg1, le_of_lt hg0⟩
  have hxt_in : x t ∈ U := by
    by_cases hac : a ≤ c
    · exact hU.out ha hc ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · exact hU.out hc ha ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hyt_in : y t ∈ U := by
    by_cases hbd : b ≤ d
    · exact hU.out hb hd ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · exact hU.out hd hb ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hxy_lt : x t < y t := by
    have : y t - x t = (1 - t) * (b - a) + t * (d - c) := by ring
    have hpos : 0 < (1 - t) * (b - a) + t * (d - c) := by
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 : 0 ≤ (1 - t) * (b - a) := mul_nonneg (by linarith [ht.2]) (by linarith)
        have h2 : 0 < t * (d - c) := mul_pos ht_pos (by linarith)
        linarith
    linarith
  have hfeq : f (x t) = f (y t) := sub_eq_zero.mp hgt
  exact ne_of_lt hxy_lt (hinj hxt_in hyt_in hfeq)

/-- A continuous function on an open interval with no local extrema is either
strictly increasing or strictly decreasing on that interval. -/
private lemma strictMono_or_strictAnti_of_no_localExtr {f : ℝ → ℝ} {U : Set ℝ}
    (hf : Continuous f) (hU_ord : Set.OrdConnected U)
    (hno : ∀ x ∈ U, ¬ IsLocalExtr f x) :
    StrictMonoOn f U ∨ StrictAntiOn f U := by
  have hinj : Set.InjOn f U := by
    intro a ha b hb hfab
    by_contra hne
    wlog hab : a < b generalizing a b
    · exact this hb ha hfab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
    have hIcc_sub : Set.Icc a b ⊆ U := hU_ord.out ha hb
    obtain ⟨cmax, hcmax_mem, hcmax⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hab)) hf.continuousOn
    obtain ⟨cmin, hcmin_mem, hcmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hab)) hf.continuousOn
    by_cases hconst : f cmax = f a ∧ f cmin = f a
    · let m := (a + b) / 2
      have hm_in : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hloc : IsLocalMax f m := by
        filter_upwards [isOpen_Ioo.mem_nhds hm_in] with t ht
        have ht_cc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hm_cc : m ∈ Set.Icc a b := ⟨le_of_lt hm_in.1, le_of_lt hm_in.2⟩
        have h1 : f t ≤ f cmax := hcmax ht_cc
        have h2 : f cmin ≤ f m := hcmin hm_cc
        linarith [hconst.1, hconst.2]
      exact hno m (hIcc_sub ⟨le_of_lt hm_in.1, le_of_lt hm_in.2⟩) (Or.inr hloc)
    · by_cases hmax_gt : f a < f cmax
      · have hcmax_ne_a : cmax ≠ a := fun h => by subst h; linarith
        have hcmax_ne_b : cmax ≠ b := fun h => by subst h; linarith
        have hcmax_ioo : cmax ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hcmax_mem.1 hcmax_ne_a.symm, lt_of_le_of_ne hcmax_mem.2 hcmax_ne_b⟩
        have hloc : IsLocalMax f cmax := by
          filter_upwards [isOpen_Ioo.mem_nhds hcmax_ioo] with t ht
          exact hcmax ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        exact hno cmax (hIcc_sub hcmax_mem) (Or.inr hloc)
      · have hmin_lt : f cmin < f a := by
          have h1 : f a ≤ f cmax := hcmax ⟨le_rfl, le_of_lt hab⟩
          have h2 : f cmin ≤ f a := hcmin ⟨le_rfl, le_of_lt hab⟩
          have hmax_eq : f cmax = f a := le_antisymm (not_lt.mp hmax_gt) h1
          have hmin_ne : f cmin ≠ f a := fun h => hconst ⟨hmax_eq, h⟩
          exact lt_of_le_of_ne h2 hmin_ne
        have hcmin_ne_a : cmin ≠ a := fun h => by subst h; linarith
        have hcmin_ne_b : cmin ≠ b := fun h => by subst h; linarith
        have hcmin_ioo : cmin ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hcmin_mem.1 hcmin_ne_a.symm, lt_of_le_of_ne hcmin_mem.2 hcmin_ne_b⟩
        have hloc : IsLocalMin f cmin := by
          filter_upwards [isOpen_Ioo.mem_nhds hcmin_ioo] with t ht
          exact hcmin ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        exact hno cmin (hIcc_sub hcmin_mem) (Or.inl hloc)
  exact strictMonoOn_or_strictAntiOn_of_injOn hf hU_ord hinj

/-- On each open interval `I_k`, `P.p` is strictly increasing if `Even k.1` and
strictly decreasing if `Odd k.1`. -/
theorem branch_monotonicity (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) :
    (Even k.1 → StrictMonoOn P.p.eval (P.openInterval k)) ∧
    (Odd k.1 → StrictAntiOn P.p.eval (P.openInterval k)) := by
  have hmono_or_anti : ∀ j : Fin (P.numExtr + 1),
      StrictMonoOn P.p.eval (P.openInterval j) ∨ StrictAntiOn P.p.eval (P.openInterval j) :=
    fun j => strictMono_or_strictAnti_of_no_localExtr P.p.continuous
      (P.isOrdConnected_openInterval j) (fun x hx => P.no_localExtr_in_openInterval j hx)
  have h0_mono : StrictMonoOn P.p.eval (P.openInterval ⟨0, Nat.zero_lt_succ _⟩) := by
    rcases hmono_or_anti ⟨0, Nat.zero_lt_succ _⟩ with hm | ha
    · exact hm
    · exfalso
      obtain ⟨x0, hx0⟩ := P.openInterval_nonempty ⟨0, Nat.zero_lt_succ _⟩
      obtain ⟨M, hM⟩ := (tendsto_atBot_atBot.mp P.tendsto_atBot) (P.p.eval x0 - 1)
      let x := min (x0 - 1) M
      have hx_lt : x < x0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hx_in : x ∈ P.openInterval ⟨0, Nat.zero_lt_succ _⟩ := by
        unfold openInterval at hx0 ⊢
        dsimp only at hx0 ⊢
        exact ⟨EReal.bot_lt_coe _, lt_trans (EReal.coe_lt_coe_iff.mpr hx_lt) hx0.2⟩
      have hgt : P.p.eval x0 < P.p.eval x := ha hx_in hx0 hx_lt
      have hle : P.p.eval x ≤ P.p.eval x0 - 1 := hM x (min_le_right _ _)
      linarith
  have hflip : ∀ (j : ℕ) (hj : j < P.numExtr),
      (StrictMonoOn P.p.eval (P.openInterval ⟨j, by omega⟩) →
        StrictAntiOn P.p.eval (P.openInterval ⟨j + 1, by omega⟩)) ∧
      (StrictAntiOn P.p.eval (P.openInterval ⟨j, by omega⟩) →
        StrictMonoOn P.p.eval (P.openInterval ⟨j + 1, by omega⟩)) := by
    intro j hj
    let c := P.extrPt ⟨j, hj⟩
    have hc_extr : IsLocalExtr P.p.eval c := P.extrPt_mem ⟨j, hj⟩
    have hδ : ∃ δ > 0, Set.Ioo (c - δ) c ⊆ P.openInterval ⟨j, by omega⟩ ∧
        Set.Ioo c (c + δ) ⊆ P.openInterval ⟨j + 1, by omega⟩ := by
      have hL : ∃ δL > 0, Set.Ioo (c - δL) c ⊆ P.openInterval ⟨j, by omega⟩ := by
        by_cases hj0 : 0 < j
        · let a := P.extrPt ⟨j - 1, by omega⟩
          have hac : a < c := P.extrPt_strictMono (Fin.mk_lt_mk.mpr (by omega))
          refine ⟨c - a, by linarith, fun x hx => ?_⟩
          unfold openInterval; dsimp only
          rw [dite_eq_left hj0, dite_eq_left hj]
          exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith [hx.1]), EReal.coe_lt_coe_iff.mpr hx.2⟩
        · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
          unfold openInterval; dsimp only
          rw [dite_eq_right hj0, dite_eq_left hj]
          exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr hx.2⟩
      have hR : ∃ δR > 0, Set.Ioo c (c + δR) ⊆ P.openInterval ⟨j + 1, by omega⟩ := by
        by_cases hj1 : j + 1 < P.numExtr
        · let b := P.extrPt ⟨j + 1, hj1⟩
          have hcb : c < b := P.extrPt_strictMono (Fin.mk_lt_mk.mpr (by omega))
          refine ⟨b - c, by linarith, fun x hx => ?_⟩
          unfold openInterval; dsimp only
          rw [dite_eq_left (Nat.zero_lt_succ j), dite_eq_left hj1]
          exact ⟨EReal.coe_lt_coe_iff.mpr hx.1, EReal.coe_lt_coe_iff.mpr (by linarith [hx.2])⟩
        · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
          unfold openInterval; dsimp only
          rw [dite_eq_left (Nat.zero_lt_succ j), dite_eq_right hj1]
          exact ⟨EReal.coe_lt_coe_iff.mpr hx.1, EReal.coe_lt_top _⟩
      obtain ⟨δL, hδL, hsubL⟩ := hL
      obtain ⟨δR, hδR, hsubR⟩ := hR
      refine ⟨min δL δR, lt_min hδL hδR,
        fun x hx => hsubL ⟨by linarith [hx.1, min_le_left δL δR], hx.2⟩,
        fun x hx => hsubR ⟨hx.1, by linarith [hx.2, min_le_right δL δR]⟩⟩
    obtain ⟨δ, hδpos, hsubL, hsubR⟩ := hδ
    constructor
    · intro hmonoL
      rcases hmono_or_anti ⟨j + 1, by omega⟩ with hmonoR | hantiR
      · exfalso
        have hltL : ∀ x ∈ Set.Ioo (c - δ) c, P.p.eval x < P.p.eval c := by
          intro x hx
          have hm := hmonoL (hsubL hx) (hsubL ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩)
            (by linarith [hx.2] : x < (x + c) / 2)
          have hle : P.p.eval ((x + c) / 2) ≤ P.p.eval c := by
            have hcont : Tendsto P.p.eval (𝓝[<] c) (𝓝 (P.p.eval c)) :=
              P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t in 𝓝[<] c, P.p.eval ((x + c) / 2) ≤ P.p.eval t := by
              filter_upwards [Ioo_mem_nhdsLT (by linarith [hx.2] : (x + c) / 2 < c)] with t ht
              exact le_of_lt (hmonoL (hsubL ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩)
                (hsubL ⟨by linarith [hx.1, ht.1, hx.2], ht.2⟩) ht.1)
            exact ge_of_tendsto hcont hev
          exact lt_of_lt_of_le hm hle
        have hgtR : ∀ x ∈ Set.Ioo c (c + δ), P.p.eval c < P.p.eval x := by
          intro x hx
          have hm := hmonoR (hsubR ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩) (hsubR hx)
            (by linarith [hx.1] : (c + x) / 2 < x)
          have hle : P.p.eval c ≤ P.p.eval ((c + x) / 2) := by
            have hcont : Tendsto P.p.eval (𝓝[>] c) (𝓝 (P.p.eval c)) :=
              P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t in 𝓝[>] c, P.p.eval t ≤ P.p.eval ((c + x) / 2) := by
              filter_upwards [Ioo_mem_nhdsGT (by linarith [hx.1] : c < (c + x) / 2)] with t ht
              exact le_of_lt (hmonoR (hsubR ⟨ht.1, by linarith [ht.2, hx.2]⟩)
                (hsubR ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩) ht.2)
            exact le_of_tendsto hcont hev
          exact lt_of_le_of_lt hle hm
        rcases hc_extr with hmin | hmax
        · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmin
          let x := c - min (δ / 2) (ε / 2)
          have hx_in : x ∈ Set.Ioo (c - δ) c :=
            ⟨by linarith [min_le_left (δ / 2) (ε / 2)], by linarith [lt_min (half_pos hδpos) (half_pos hε)]⟩
          have hx_dist : dist x c < ε := by
            rw [Real.dist_eq, abs_of_neg (by linarith [hx_in.2])]
            linarith [min_le_right (δ / 2) (ε / 2)]
          exact not_lt_of_ge (hle hx_dist) (hltL x hx_in)
        · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmax
          let x := c + min (δ / 2) (ε / 2)
          have hx_in : x ∈ Set.Ioo c (c + δ) :=
            ⟨by linarith [lt_min (half_pos hδpos) (half_pos hε)], by linarith [min_le_left (δ / 2) (ε / 2)]⟩
          have hx_dist : dist x c < ε := by
            rw [Real.dist_eq, abs_of_pos (by linarith [hx_in.1])]
            linarith [min_le_right (δ / 2) (ε / 2)]
          exact not_lt_of_ge (hle hx_dist) (hgtR x hx_in)
      · exact hantiR
    · intro hantiL
      rcases hmono_or_anti ⟨j + 1, by omega⟩ with hmonoR | hantiR
      · exact hmonoR
      · exfalso
        have hgtL : ∀ x ∈ Set.Ioo (c - δ) c, P.p.eval c < P.p.eval x := by
          intro x hx
          have hm := hantiL (hsubL hx) (hsubL ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩)
            (by linarith [hx.2] : x < (x + c) / 2)
          have hle : P.p.eval c ≤ P.p.eval ((x + c) / 2) := by
            have hcont : Tendsto P.p.eval (𝓝[<] c) (𝓝 (P.p.eval c)) :=
              P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t in 𝓝[<] c, P.p.eval t ≤ P.p.eval ((x + c) / 2) := by
              filter_upwards [Ioo_mem_nhdsLT (by linarith [hx.2] : (x + c) / 2 < c)] with t ht
              exact le_of_lt (hantiL (hsubL ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩)
                (hsubL ⟨by linarith [hx.1, ht.1, hx.2], ht.2⟩) ht.1)
            exact le_of_tendsto hcont hev
          exact lt_of_le_of_lt hle hm
        have hltR : ∀ x ∈ Set.Ioo c (c + δ), P.p.eval x < P.p.eval c := by
          intro x hx
          have hm := hantiR (hsubR ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩) (hsubR hx)
            (by linarith [hx.1] : (c + x) / 2 < x)
          have hle : P.p.eval ((c + x) / 2) ≤ P.p.eval c := by
            have hcont : Tendsto P.p.eval (𝓝[>] c) (𝓝 (P.p.eval c)) :=
              P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t in 𝓝[>] c, P.p.eval ((c + x) / 2) ≤ P.p.eval t := by
              filter_upwards [Ioo_mem_nhdsGT (by linarith [hx.1] : c < (c + x) / 2)] with t ht
              exact le_of_lt (hantiR (hsubR ⟨ht.1, by linarith [ht.2, hx.2]⟩)
                (hsubR ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩) ht.2)
            exact ge_of_tendsto hcont hev
          exact lt_of_lt_of_le hm hle
        rcases hc_extr with hmin | hmax
        · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmin
          let x := c + min (δ / 2) (ε / 2)
          have hx_in : x ∈ Set.Ioo c (c + δ) :=
            ⟨by linarith [lt_min (half_pos hδpos) (half_pos hε)], by linarith [min_le_left (δ / 2) (ε / 2)]⟩
          have hx_dist : dist x c < ε := by
            rw [Real.dist_eq, abs_of_pos (by linarith [hx_in.1])]
            linarith [min_le_right (δ / 2) (ε / 2)]
          exact not_lt_of_ge (hle hx_dist) (hltR x hx_in)
        · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmax
          let x := c - min (δ / 2) (ε / 2)
          have hx_in : x ∈ Set.Ioo (c - δ) c :=
            ⟨by linarith [min_le_left (δ / 2) (ε / 2)], by linarith [lt_min (half_pos hδpos) (half_pos hε)]⟩
          have hx_dist : dist x c < ε := by
            rw [Real.dist_eq, abs_of_neg (by linarith [hx_in.2])]
            linarith [min_le_right (δ / 2) (ε / 2)]
          exact not_lt_of_ge (hle hx_dist) (hgtL x hx_in)
  have hind : ∀ (j : ℕ) (hj : j < P.numExtr + 1),
      (Even j → StrictMonoOn P.p.eval (P.openInterval ⟨j, hj⟩)) ∧
      (Odd j → StrictAntiOn P.p.eval (P.openInterval ⟨j, hj⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨fun _ => h0_mono, fun h => absurd h (by simp)⟩
    | succ j ih =>
      intro hj
      have hj' : j < P.numExtr := by omega
      have hprev := ih (by omega)
      constructor
      · intro heven
        have hodd : Odd j := by obtain ⟨r, hr⟩ := heven; exact ⟨r - 1, by omega⟩
        exact (hflip j hj').2 (hprev.2 hodd)
      · intro hodd
        have heven : Even j := by obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
        exact (hflip j hj').1 (hprev.1 heven)
  exact hind k.1 k.2

/-- **The number of strict local extrema of an odd-degree real polynomial is even** (§3). -/
theorem even_numExtr (P : OddPosLeadPoly) : Even P.numExtr := by
  by_contra hnot
  have hodd : Odd P.numExtr := Nat.not_even_iff_odd.mp hnot
  have hanti := (P.branch_monotonicity ⟨P.numExtr, Nat.lt_succ_self _⟩).2 hodd
  obtain ⟨x0, hx0⟩ := P.openInterval_nonempty ⟨P.numExtr, Nat.lt_succ_self _⟩
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp P.tendsto_atTop) (P.p.eval x0 + 1)
  let x := max (x0 + 1) M
  have hx_gt : x0 < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx_in : x ∈ P.openInterval ⟨P.numExtr, Nat.lt_succ_self _⟩ := by
    unfold openInterval at hx0 ⊢
    dsimp only at hx0 ⊢
    rw [dite_eq_right (lt_irrefl P.numExtr)]
    exact ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.mpr hx_gt), EReal.coe_lt_top _⟩
  have hlt : P.p.eval x < P.p.eval x0 := hanti hx0 hx_in hx_gt
  have hge : P.p.eval x0 + 1 ≤ P.p.eval x := hM x (le_max_right _ _)
  linarith

/-- The closed range `overline{J_k} = closure (p(I_k))` of the `k`-th monotone branch. -/
noncomputable def closedRange (P : OddPosLeadPoly) (k : Fin (P.numExtr + 1)) : ClosedInterval :=
  if h0 : k.1 = 0 then
    if h1 : 0 < P.numExtr then
      ⟨⊥, ((P.p.eval (P.extrPt ⟨0, h1⟩) : ℝ) : EReal), bot_le, bot_lt_top, EReal.bot_lt_coe _⟩
    else
      ⟨⊥, ⊤, bot_le, bot_lt_top, bot_lt_top⟩
  else if h1 : k.1 < P.numExtr then
    let yL := P.p.eval (P.extrPt ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1⟩)
    let yR := P.p.eval (P.extrPt ⟨k.1, h1⟩)
    ⟨(min yL yR : EReal), (max yL yR : EReal),
      EReal.coe_le_coe_iff.mpr min_le_max, EReal.coe_lt_top _, EReal.bot_lt_coe _⟩
  else
    ⟨((P.p.eval (P.extrPt ⟨P.numExtr - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (Nat.le_of_lt_succ k.isLt)) (Nat.succ_pos 0)⟩) : ℝ) : EReal), ⊤,
      le_top, EReal.coe_lt_top _, bot_lt_top⟩

/-- At each adjacent pair of extrema `c_{2j}` and `c_{2j+1}` (a local max followed by a local min),
we have `p(c_{2j+1}) < p(c_{2j})`. -/
lemma eval_extr_decreasing (P : OddPosLeadPoly) {j : ℕ} (hj : 2 * j + 1 < P.numExtr) :
    P.p.eval (P.extrPt ⟨2 * j + 1, hj⟩) < P.p.eval (P.extrPt ⟨2 * j, by omega⟩) := by
  let a := P.extrPt ⟨2 * j, by omega⟩
  let b := P.extrPt ⟨2 * j + 1, hj⟩
  have hab : a < b := P.extrPt_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hanti := (P.branch_monotonicity ⟨2 * j + 1, by omega⟩).2 ⟨j, rfl⟩
  let m1 := (2 * a + b) / 3
  let m2 := (a + 2 * b) / 3
  have hm1_in : m1 ∈ P.openInterval ⟨2 * j + 1, by omega⟩ := by
    unfold openInterval; dsimp only
    rw [dite_eq_left (by omega : 0 < 2 * j + 1), dite_eq_left hj]
    exact ⟨EReal.coe_lt_coe_iff.mpr (by dsimp [m1]; linarith),
      EReal.coe_lt_coe_iff.mpr (by dsimp [m1]; linarith)⟩
  have hm2_in : m2 ∈ P.openInterval ⟨2 * j + 1, by omega⟩ := by
    unfold openInterval; dsimp only
    rw [dite_eq_left (by omega : 0 < 2 * j + 1), dite_eq_left hj]
    exact ⟨EReal.coe_lt_coe_iff.mpr (by dsimp [m2]; linarith),
      EReal.coe_lt_coe_iff.mpr (by dsimp [m2]; linarith)⟩
  have hmid : P.p.eval m2 < P.p.eval m1 := hanti hm1_in hm2_in (by dsimp [m1, m2]; linarith)
  have hle1 : P.p.eval m1 ≤ P.p.eval a := by
    have hcont : Tendsto P.p.eval (𝓝[>] a) (𝓝 (P.p.eval a)) :=
      P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] a, P.p.eval m1 ≤ P.p.eval t := by
      filter_upwards [Ioo_mem_nhdsGT (by dsimp [m1]; linarith : a < m1)] with t ht
      have ht_in : t ∈ P.openInterval ⟨2 * j + 1, by omega⟩ := by
        unfold openInterval; dsimp only
        rw [dite_eq_left (by omega : 0 < 2 * j + 1), dite_eq_left hj]
        exact ⟨EReal.coe_lt_coe_iff.mpr ht.1, EReal.coe_lt_coe_iff.mpr (by dsimp [m1] at ht; linarith [ht.2])⟩
      exact le_of_lt (hanti ht_in hm1_in ht.2)
    exact ge_of_tendsto hcont hev
  have hle2 : P.p.eval b ≤ P.p.eval m2 := by
    have hcont : Tendsto P.p.eval (𝓝[<] b) (𝓝 (P.p.eval b)) :=
      P.p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] b, P.p.eval t ≤ P.p.eval m2 := by
      filter_upwards [Ioo_mem_nhdsLT (by dsimp [m2]; linarith : m2 < b)] with t ht
      have ht_in : t ∈ P.openInterval ⟨2 * j + 1, by omega⟩ := by
        unfold openInterval; dsimp only
        rw [dite_eq_left (by omega : 0 < 2 * j + 1), dite_eq_left hj]
        have ha_eq : P.extrPt ⟨2 * j + 1 - 1, by omega⟩ = a := rfl
        exact ⟨EReal.coe_lt_coe_iff.mpr (by rw [ha_eq]; dsimp [m2] at ht; linarith [ht.1]), EReal.coe_lt_coe_iff.mpr ht.2⟩
      exact le_of_lt (hanti hm2_in ht_in ht.1)
    exact le_of_tendsto hcont hev
  change P.p.eval b < P.p.eval a
  linarith

/-- Minimum scalar cover number `τ(P)` of `ℝ` by the closed branch ranges of `P`. -/
noncomputable def tau (P : OddPosLeadPoly) : ℕ :=
  minCoverCount P.closedRange Set.univ

/-- **Covering by the `a + 1` increasing branches (§3)**:
The `numExtr / 2 + 1` increasing branches alone cover `ℝ` with their closed ranges. -/
theorem increasing_branches_cover_univ (P : OddPosLeadPoly) :
    IsIntervalCover P.closedRange Set.univ
      (Finset.univ.filter fun k : Fin (P.numExtr + 1) => Even k.1) := by
  obtain ⟨a, ha⟩ := P.even_numExtr
  have ha2 : P.numExtr = 2 * a := by omega
  have hcov_step : ∀ (j : ℕ) (hj : j ≤ a) (x : ℝ),
      (x : EReal) ≤ (P.closedRange ⟨2 * j, by omega⟩).hi →
      ∃ r : ℕ, ∃ hr : r ≤ j, x ∈ (P.closedRange ⟨2 * r, by omega⟩).toSet := by
    intro j
    induction j with
    | zero =>
      intro hj x hx
      refine ⟨0, le_rfl, ?_, hx⟩
      unfold closedRange; simp only [↓reduceDIte]
      split_ifs <;> exact bot_le
    | succ j ih =>
      intro hj x hx
      by_cases hmem : (P.closedRange ⟨2 * (j + 1), by omega⟩).lo ≤ (x : EReal)
      · exact ⟨j + 1, le_rfl, hmem, hx⟩
      · push Not at hmem
        have hlt_prev : (x : EReal) ≤ (P.closedRange ⟨2 * j, by omega⟩).hi := by
          have hdec : P.p.eval (P.extrPt ⟨2 * j + 1, by omega⟩) <
              P.p.eval (P.extrPt ⟨2 * j, by omega⟩) :=
            P.eval_extr_decreasing (by omega)
          have hlo_le : (P.closedRange ⟨2 * (j + 1), by omega⟩).lo ≤
              ((P.p.eval (P.extrPt ⟨2 * j + 1, by omega⟩) : ℝ) : EReal) := by
            unfold closedRange
            rw [dite_eq_right (by omega : 2 * (j + 1) ≠ 0)]
            split_ifs with hlt
            · exact EReal.coe_le_coe_iff.mpr (min_le_left _ _)
            · dsimp only
              change ¬ 2 * (j + 1) < P.numExtr at hlt
              have hidx : (⟨P.numExtr - 1, by omega⟩ : Fin P.numExtr) = ⟨2 * j + 1, by omega⟩ :=
                Fin.ext (by change P.numExtr - 1 = 2 * j + 1; omega)
              rw [hidx]
          have hhi_ge : ((P.p.eval (P.extrPt ⟨2 * j, by omega⟩) : ℝ) : EReal) ≤
              (P.closedRange ⟨2 * j, by omega⟩).hi := by
            unfold closedRange
            by_cases hj0 : j = 0
            · subst hj0
              rw [dite_eq_left rfl, dite_eq_left (by omega : 0 < P.numExtr)]
            · rw [dite_eq_right (by omega : 2 * j ≠ 0), dite_eq_left (by omega : 2 * j < P.numExtr)]
              exact EReal.coe_le_coe_iff.mpr (le_max_right _ _)
          exact le_of_lt (lt_of_lt_of_le hmem (hlo_le.trans ((EReal.coe_le_coe_iff.mpr (le_of_lt hdec)).trans hhi_ge)))
        obtain ⟨r, hr, hxr⟩ := ih (by omega) x hlt_prev
        exact ⟨r, by omega, hxr⟩
  intro x _
  have hx_top : (x : EReal) ≤ (P.closedRange ⟨2 * a, by omega⟩).hi := by
    unfold closedRange
    by_cases ha0 : a = 0
    · subst ha0; rw [dite_eq_left rfl, dite_eq_right (by omega : ¬ 0 < P.numExtr)]; exact le_top
    · rw [dite_eq_right (by omega : 2 * a ≠ 0), dite_eq_right (by omega : ¬ 2 * a < P.numExtr)]; exact le_top
  obtain ⟨r, hr, hxr⟩ := hcov_step a le_rfl x hx_top
  refine Set.mem_iUnion.mpr ⟨⟨2 * r, by omega⟩, Set.mem_iUnion.mpr ⟨?_, hxr⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by change 2 * r = r + r; omega⟩⟩

lemma closedRange_covers_univ (P : OddPosLeadPoly) :
    IsIntervalCover P.closedRange Set.univ Finset.univ := fun x hx => by
  have := P.increasing_branches_cover_univ hx
  simp only [Set.mem_iUnion, exists_prop] at this ⊢
  obtain ⟨k, _, hk⟩ := this
  exact ⟨k, Finset.mem_univ k, hk⟩

theorem tau_pos (P : OddPosLeadPoly) : 1 ≤ P.tau :=
  minCoverCount_pos_of_nonempty P.closedRange ⟨0, Set.mem_univ 0⟩ P.closedRange_covers_univ

/-- **Degree Upper Bound on `τ(P)` (§3)**:
`τ(P) ≤ P.numExtr / 2 + 1 ≤ (P.p.natDegree + 1) / 2`. -/
theorem tau_le_half_deg_succ (P : OddPosLeadPoly) :
    P.tau ≤ (P.p.natDegree + 1) / 2 := by
  obtain ⟨a, ha⟩ := P.even_numExtr
  have h1 : P.tau ≤ (Finset.univ.filter fun k : Fin (P.numExtr + 1) => Even k.1).card :=
    minCoverCount_le_of_cover P.closedRange Set.univ P.increasing_branches_cover_univ
  have hcard : (Finset.univ.filter fun k : Fin (P.numExtr + 1) => Even k.1).card = a + 1 := by
    let f : Fin (a + 1) → Fin (P.numExtr + 1) := fun r => ⟨2 * r.1, by omega⟩
    have hf : Function.Injective f := fun r1 r2 h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    have himg : Finset.univ.image f = Finset.univ.filter (fun k : Fin (P.numExtr + 1) => Even k.1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨r.1, by dsimp [f]; omega⟩
      · rintro ⟨r, hr⟩; exact ⟨⟨r, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hdeg := P.card_extrFinset_le
  change P.numExtr ≤ P.p.natDegree - 1 at hdeg
  rw [hcard] at h1
  have hodd := P.odd_deg
  obtain ⟨d, hd⟩ := hodd
  omega

/-- **Degree Upper Bound on the Strategy Count `K(n, τ)` (§3)**:
`Nat.choose (n + P.tau - 1) n ≤ Nat.choose (n + (P.p.natDegree - 1) / 2) n`. -/
theorem strategyCount_le_degree_bound (P : OddPosLeadPoly) (n : ℕ) :
    Nat.choose (n + P.tau - 1) n ≤ Nat.choose (n + (P.p.natDegree - 1) / 2) n := by
  have hτ := P.tau_le_half_deg_succ
  have hpos := P.tau_pos
  obtain ⟨k, hk⟩ := P.odd_deg
  have hle : n + P.tau - 1 ≤ n + (P.p.natDegree - 1) / 2 := by omega
  exact Nat.choose_le_choose n hle

/-! ### Cubic Model (§4): `p(u) = u^3 - 3 a^2 u` -/

private lemma cubic_natDegree (a : ℝ) :
    (X ^ 3 - C (3 * a ^ 2) * X : ℝ[X]).natDegree = 3 := by
  have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (C (3 * a ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by
    calc (C (3 * a ^ 2) * X : ℝ[X]).natDegree
        ≤ (C (3 * a ^ 2) : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]

/-- The cubic polynomial `p(u) = u^3 - 3 a^2 u`. -/
noncomputable def cubicPoly (a : ℝ) : OddPosLeadPoly where
  p := X ^ 3 - C (3 * a ^ 2) * X
  odd_deg := by rw [cubic_natDegree]; exact ⟨1, rfl⟩
  pos_lead := by
    have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2 : (C (3 * a ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by
      calc (C (3 * a ^ 2) * X : ℝ[X]).natDegree
          ≤ (C (3 * a ^ 2) : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have hdeg_lt : (C (3 * a ^ 2) * X : ℝ[X]).degree < (X ^ 3 : ℝ[X]).degree :=
      Polynomial.degree_lt_degree (by omega)
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt]
    simp

/-- For `a = 0`, `p(u) = u^3` has no local extrema and `τ = 1`. -/
theorem cubicPoly_zero_tau : (cubicPoly 0).tau = 1 := by
  have hno : (cubicPoly 0).numExtr = 0 := by
    unfold numExtr
    rw [Finset.card_eq_zero]
    ext c
    simp only [mem_extrFinset, Finset.notMem_empty, iff_false]
    intro hc
    have hsm : StrictMono (cubicPoly 0).p.eval := by
      have heq : (cubicPoly 0).p.eval = fun x : ℝ => x ^ 3 := by
        ext x; simp [cubicPoly]
      rw [heq]
      exact Odd.strictMono_pow (⟨1, rfl⟩ : Odd 3)
    rcases hc with hmin | hmax
    · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmin
      have hlt := hsm (show c - ε / 2 < c by linarith)
      have hdist : dist (c - ε / 2) c < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      exact not_lt_of_ge (hle hdist) hlt
    · obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmax
      have hlt := hsm (show c < c + ε / 2 by linarith)
      have hdist : dist (c + ε / 2) c < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      exact not_lt_of_ge (hle hdist) hlt
  have hle : (cubicPoly 0).tau ≤ 1 := by
    have h2 : (cubicPoly 0).tau ≤
        (Finset.univ.filter fun k : Fin ((cubicPoly 0).numExtr + 1) => Even k.1).card :=
      minCoverCount_le_of_cover _ _ (cubicPoly 0).increasing_branches_cover_univ
    rw [hno] at h2
    exact h2.trans (by simp)
  have hge := (cubicPoly 0).tau_pos
  omega

/-- For `a > 0`, `p(u) = u^3 - 3 a^2 u` has `τ = 2`, with strategy count `n + 1`. -/
theorem cubicPoly_pos_tau {a : ℝ} (ha : 0 < a) : (cubicPoly a).tau = 2 := by
  have hle : (cubicPoly a).tau ≤ 2 := by
    have h := (cubicPoly a).tau_le_half_deg_succ
    have hdeg : (cubicPoly a).p.natDegree = 3 := cubic_natDegree a
    omega
  have hderiv : (cubicPoly a).p.derivative = C 3 * X ^ 2 - C (3 * a ^ 2) := by
    simp only [cubicPoly, derivative_sub, derivative_pow, derivative_X, derivative_mul,
      derivative_C, zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  have hextr_set : (cubicPoly a).extrFinset = {-a, a} := by
    ext c
    simp only [mem_extrFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      have hd0 := (cubicPoly a).deriv_eq_zero_of_isLocalExtr hc
      rw [hderiv] at hd0
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hd0
      have hsq : c ^ 2 = a ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (hc | hc)
      · rw [hc]; refine Or.inr ?_
        filter_upwards [Metric.ball_mem_nhds (-a) ha] with x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hlt : x < 2 * a := by
          have := (abs_lt.mp hx).2; linarith
        simp only [cubicPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
        have hfac : (x ^ 3 - 3 * a ^ 2 * x) - ((-a) ^ 3 - 3 * a ^ 2 * (-a)) =
            (x + a) ^ 2 * (x - 2 * a) := by ring
        have hnonpos : (x + a) ^ 2 * (x - 2 * a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
        linarith
      · rw [hc]; refine Or.inl ?_
        filter_upwards [Metric.ball_mem_nhds a ha] with x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hgt : -2 * a < x := by
          have := (abs_lt.mp hx).1; linarith
        simp only [cubicPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
        have hfac : (x ^ 3 - 3 * a ^ 2 * x) - (a ^ 3 - 3 * a ^ 2 * a) =
            (x - a) ^ 2 * (x + 2 * a) := by ring
        have hnonneg : 0 ≤ (x - a) ^ 2 * (x + 2 * a) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith
  have hnum : (cubicPoly a).numExtr = 2 := by
    unfold numExtr
    rw [hextr_set, Finset.card_pair (by linarith)]
  let b := 2 * a ^ 3
  let z : Fin 2 → ℝ := fun i => if i.1 = 0 then -(b + 1) else (b + 1)
  have hsep : ∀ k (i j : Fin 2),
      z i ∈ ((cubicPoly a).closedRange k).toSet → z j ∈ ((cubicPoly a).closedRange k).toSet → i = j := by
    intro k i j hi hj
    by_contra hne
    have hboth : -(b + 1) ∈ ((cubicPoly a).closedRange k).toSet ∧
        (b + 1) ∈ ((cubicPoly a).closedRange k).toSet := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact ⟨hi, hj⟩
      · exact ⟨hj, hi⟩
      · exact absurd rfl hne
    have hk3 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
    have he0 : (cubicPoly a).extrPt ⟨0, by omega⟩ = -a := by
      have hmem := (cubicPoly a).extrPt_mem ⟨0, by omega⟩
      rw [← (cubicPoly a).mem_extrFinset, hextr_set, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h
      · have hlt := (cubicPoly a).extrPt_strictMono
          (show (⟨0, by omega⟩ : Fin (cubicPoly a).numExtr) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hmem1 := (cubicPoly a).extrPt_mem ⟨1, by omega⟩
        rw [← (cubicPoly a).mem_extrFinset, hextr_set, Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h1 | h1 <;> linarith
    have he1 : (cubicPoly a).extrPt ⟨1, by omega⟩ = a := by
      have hmem := (cubicPoly a).extrPt_mem ⟨1, by omega⟩
      rw [← (cubicPoly a).mem_extrFinset, hextr_set, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have hlt := (cubicPoly a).extrPt_strictMono
          (show (⟨0, by omega⟩ : Fin (cubicPoly a).numExtr) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        linarith
      · exact h
    have hval0 : (cubicPoly a).p.eval (-a) = b := by
      simp only [cubicPoly, b, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; ring
    have hval1 : (cubicPoly a).p.eval a = -b := by
      simp only [cubicPoly, b, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; ring
    rcases hk3 with hk0 | hk1 | hk2
    · have hhi := hboth.2.2
      unfold closedRange at hhi
      rw [dite_eq_left hk0, dite_eq_left (by omega : 0 < (cubicPoly a).numExtr)] at hhi
      dsimp only at hhi
      rw [he0, hval0, EReal.coe_le_coe_iff] at hhi
      linarith
    · have hhi := hboth.2.2
      unfold closedRange at hhi
      rw [dite_eq_right (by omega : k.1 ≠ 0), dite_eq_left (by omega : k.1 < (cubicPoly a).numExtr)] at hhi
      dsimp only at hhi
      have hidx0 : (⟨k.1 - 1, by omega⟩ : Fin (cubicPoly a).numExtr) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx1 : (⟨k.1, by omega⟩ : Fin (cubicPoly a).numExtr) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx0, hidx1, he0, he1, hval0, hval1] at hhi
      have hb0 : 0 < b := by positivity
      have hmax_e : max (b : EReal) ((-b : ℝ) : EReal) = (b : EReal) :=
        max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))
      rw [hmax_e, EReal.coe_le_coe_iff] at hhi
      linarith
    · have hlo := hboth.1.1
      unfold closedRange at hlo
      rw [dite_eq_right (by omega : k.1 ≠ 0), dite_eq_right (by omega : ¬ k.1 < (cubicPoly a).numExtr)] at hlo
      dsimp only at hlo
      have hidx1 : (⟨(cubicPoly a).numExtr - 1, by omega⟩ : Fin (cubicPoly a).numExtr) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, he1, hval1, EReal.coe_le_coe_iff] at hlo
      linarith
  have hge : 2 ≤ (cubicPoly a).tau := by
    unfold tau
    obtain ⟨T, hTcard, hTcov⟩ := exists_minCover (cubicPoly a).closedRange Set.univ (cubicPoly a).closedRange_covers_univ
    rw [← hTcard]
    exact card_ge_of_separated_witnesses _ Set.univ z (fun _ => Set.mem_univ _) hsep hTcov
  omega

end OddPosLeadPoly

end StructureCompetition.MatrixPolynomial
