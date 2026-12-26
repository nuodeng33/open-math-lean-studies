import SegmentTransfer.Setup
import SegmentTransfer.TemplateVerify

/-!
# Symbolic Circuit Layers 0..r for `SEGMENT-TRANSFER` (`CircuitLayers`)

Builds the first three stages of the symbolic circuit over `Param (ParamIdx m i spec)`:
1. `TemplateDegOK`: computable degree/layer invariants satisfied by all 8 verified templates.
2. `ParamIdx`: finite parameter index type with `Fintype` instance.
3. Stage 0: binary powers `X^(2^j)`, Layer-0 powers `X^0..X^{A₀}`, `Z₀^0..Z₀^{512}`,
   `Z^0..Z^{W/M}`, and diagonal basis `u_j = Z^j * ∑_{l'<M} X^{l'}`.
4. Stage 1 (Layers 0..6): template registers `tmplReg` in `(spec.N - spec.w 0) * M₀ m i`
   extra gates (so Stage 0 Layer-0 + Stage 1 = `n₇ m i` main gates), with `natDegree < d(s) * M₀`,
   exact `BasePolyForm` decomposition of `baseVal`, and exact `tangent` recurrence.
5. Stage 2 (Layers 7..r): long layers `7..s₀` and short tail layers `s₀+1..r` in
   `(depth m - 6) * A m i` main gates plus fixed-monomial overhead, with `natDegree < bCap m i s`,
   exact `BasePolyForm` decomposition of `baseVal`, and exact `tangent` recurrence.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify
open Polynomial

noncomputable section

/-! ## Section 1: Template Degree & Layer Invariants (`TemplateDegOK`) -/

/-- Structural degree and layer-monotonicity invariants for a 7-layer `TemplateSpec`. -/
structure TemplateDegOK (i : Fin 8) (spec : TemplateSpec) : Prop where
  w0_eq : spec.w 0 = (table i).width 0
  w0_pos : 0 < spec.w 0
  cap_eq : spec.cap = (table i).cap
  d0_eq : spec.d 0 = spec.w 0
  d6_le : spec.d ⟨6, by decide⟩ ≤ spec.cap
  d_double : ∀ s : Fin 6, 2 * spec.d s.castSucc ≤ spec.d s.succ
  d_diff_le : ∀ s : Fin 6, spec.d s.succ - spec.d s.castSucc ≤ 256
  Ns0_eq : spec.Ns 0 = spec.w 0
  Ns6_eq : spec.Ns ⟨6, by decide⟩ = spec.N
  Ns_mono : ∀ s : Fin 6, spec.Ns s.castSucc ≤ spec.Ns s.succ
  gate_bounds : ∀ (k : ℕ) (hk : k < spec.srcGates.size) (hk' : k < spec.tgtGates.size)
      (s : Fin 6),
      spec.Ns s.castSucc ≤ spec.w 0 + k → spec.w 0 + k < spec.Ns s.succ →
      (spec.srcGates[k]).nPrev ≤ spec.Ns s.castSucc ∧
      (spec.tgtGates[k]).nPrev ≤ spec.Ns s.castSucc ∧
      (spec.srcGates[k]).A1.length - 1 ≤ spec.d s.succ - spec.d s.castSucc ∧
      (spec.srcGates[k]).A2.length - 1 ≤ spec.d s.succ - spec.d s.castSucc ∧
      (spec.tgtGates[k]).D1.length - 1 ≤ spec.d s.succ - spec.d s.castSucc ∧
      (spec.tgtGates[k]).D2.length - 1 ≤ spec.d s.succ - spec.d s.castSucc

/-- Computable `Bool` checker for `TemplateDegOK`. -/
def checkTemplateDegOK (i : Fin 8) (spec : TemplateSpec) : Bool :=
  decide (spec.w 0 = (table i).width 0) &&
  decide (0 < spec.w 0) &&
  decide (spec.cap = (table i).cap) &&
  decide (spec.d 0 = spec.w 0) &&
  decide (spec.d ⟨6, by decide⟩ ≤ spec.cap) &&
  (List.finRange 6).all (fun s =>
    decide (2 * spec.d s.castSucc ≤ spec.d s.succ) &&
    decide (spec.d s.succ - spec.d s.castSucc ≤ 256) &&
    decide (spec.Ns s.castSucc ≤ spec.Ns s.succ)) &&
  decide (spec.Ns 0 = spec.w 0) &&
  decide (spec.Ns ⟨6, by decide⟩ = spec.N) &&
  (List.range spec.srcGates.size).all (fun k =>
    let sg := spec.srcGates.getD k ⟨0, [], [], [], []⟩
    let tg := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
    (List.finRange 6).all (fun s =>
      if spec.Ns s.castSucc ≤ spec.w 0 + k ∧ spec.w 0 + k < spec.Ns s.succ then
        decide (sg.nPrev ≤ spec.Ns s.castSucc) &&
        decide (tg.nPrev ≤ spec.Ns s.castSucc) &&
        decide (sg.A1.length - 1 ≤ spec.d s.succ - spec.d s.castSucc) &&
        decide (sg.A2.length - 1 ≤ spec.d s.succ - spec.d s.castSucc) &&
        decide (tg.D1.length - 1 ≤ spec.d s.succ - spec.d s.castSucc) &&
        decide (tg.D2.length - 1 ≤ spec.d s.succ - spec.d s.castSucc)
      else true))

theorem templateDegOK_of_check {i : Fin 8} {spec : TemplateSpec}
    (h : checkTemplateDegOK i spec = true) : TemplateDegOK i spec := by
  simp only [checkTemplateDegOK, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, List.mem_range, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw0, hw0p⟩, hcap⟩, hd0⟩, hd6⟩, hall6⟩, hNs0⟩, hNs6⟩, hgates⟩ := h
  refine ⟨hw0, hw0p, hcap, hd0, hd6,
    fun s => (hall6 s).1.1,
    fun s => (hall6 s).1.2,
    hNs0, hNs6,
    fun s => (hall6 s).2,
    fun k hk hk' s hlo hhi => ?_⟩
  have hgk := hgates k hk s
  simp only [hlo, hhi, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hgk
  have hsg : spec.srcGates.getD k ⟨0, [], [], [], []⟩ = spec.srcGates[k] := by
    simp [Array.getD, hk]
  have htg : spec.tgtGates.getD k ⟨0, [], [], [], []⟩ = spec.tgtGates[k] := by
    simp [Array.getD, hk']
  rw [hsg, htg] at hgk
  exact ⟨hgk.1.1.1.1.1, hgk.1.1.1.1.2, hgk.1.1.1.2, hgk.1.1.2, hgk.1.2, hgk.2⟩

lemma TemplateDegOK.Ns_le_of_le {i : Fin 8} {spec : TemplateSpec} (h : TemplateDegOK i spec)
    {a b : Fin 7} (hab : a ≤ b) : spec.Ns a ≤ spec.Ns b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a ≤ b at hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b' ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h.Ns_mono ⟨b', by omega⟩)

lemma TemplateDegOK.d_le_of_le {i : Fin 8} {spec : TemplateSpec} (h : TemplateDegOK i spec)
    {a b : Fin 7} (hab : a ≤ b) : spec.d a ≤ spec.d b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a ≤ b at hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b' ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := h.d_double ⟨b', by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h2
      exact h1.trans (by omega)

/-- Layer index `layerOf spec idx : Fin 7` (the smallest `s : Fin 7` with `idx < spec.Ns s`). -/
def layerOf (spec : TemplateSpec) (idx : ℕ) : Fin 7 :=
  if idx < spec.Ns ⟨0, by decide⟩ then ⟨0, by decide⟩
  else if idx < spec.Ns ⟨1, by decide⟩ then ⟨1, by decide⟩
  else if idx < spec.Ns ⟨2, by decide⟩ then ⟨2, by decide⟩
  else if idx < spec.Ns ⟨3, by decide⟩ then ⟨3, by decide⟩
  else if idx < spec.Ns ⟨4, by decide⟩ then ⟨4, by decide⟩
  else if idx < spec.Ns ⟨5, by decide⟩ then ⟨5, by decide⟩
  else ⟨6, by decide⟩

lemma layerOf_lt_w0 {i : Fin 8} {spec : TemplateSpec} (h : TemplateDegOK i spec)
    {idx : ℕ} (hidx : idx < spec.w 0) : layerOf spec idx = 0 := by
  unfold layerOf
  have h0 : idx < spec.Ns ⟨0, by decide⟩ := by
    have := h.Ns0_eq
    change spec.Ns ⟨0, by decide⟩ = spec.w 0 at this
    omega
  simp only [h0, ↓reduceIte]; rfl

lemma layerOf_spec {i : Fin 8} {spec : TemplateSpec} (h : TemplateDegOK i spec)
    {idx : ℕ} (hlo : spec.w 0 ≤ idx) (hhi : idx < spec.N) :
    ∃ s : Fin 6, layerOf spec idx = s.succ ∧
      spec.Ns s.castSucc ≤ idx ∧ idx < spec.Ns s.succ := by
  unfold layerOf
  have h0 : ¬ idx < spec.Ns ⟨0, by decide⟩ := by
    have := h.Ns0_eq
    change spec.Ns ⟨0, by decide⟩ = spec.w 0 at this
    omega
  have h6 : idx < spec.Ns ⟨6, by decide⟩ := by
    have := h.Ns6_eq
    change spec.Ns ⟨6, by decide⟩ = spec.N at this
    omega
  simp only [h0, ↓reduceIte]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨⟨0, by decide⟩, rfl, by simpa [Fin.castSucc_mk] using Nat.le_of_not_lt h0, h1⟩
  · exact ⟨⟨1, by decide⟩, rfl, by simpa [Fin.castSucc_mk] using Nat.le_of_not_lt h1, h2⟩
  · exact ⟨⟨2, by decide⟩, rfl, by simpa [Fin.castSucc_mk] using Nat.le_of_not_lt h2, h3⟩
  · exact ⟨⟨3, by decide⟩, rfl, by simpa [Fin.castSucc_mk] using Nat.le_of_not_lt h3, h4⟩
  · exact ⟨⟨4, by decide⟩, rfl, by simpa [Fin.castSucc_mk] using Nat.le_of_not_lt h4, h5⟩
  · exact ⟨⟨5, by decide⟩, rfl, by simpa [Fin.castSucc_mk] using Nat.le_of_not_lt h5, h6⟩

lemma layerOf_mono_lt {i : Fin 8} {spec : TemplateSpec} (_h : TemplateDegOK i spec)
    {t : ℕ} {s : Fin 6} (ht : t < spec.Ns s.castSucc) :
    layerOf spec t ≤ s.castSucc := by
  unfold layerOf
  fin_cases s <;> simp only [Fin.castSucc_mk, Fin.le_def] at ht ⊢ <;> split_ifs <;>
    decide

/-! ## Section 2: Finite Parameter Index Type (`ParamIdx`) -/

/-- Parameter index type for the `SEGMENT-TRANSFER` symbolic circuit. -/
inductive ParamIdx (m : ℕ) (i : Fin 8) (spec : TemplateSpec) : Type
  | eps
  | tmpl1 (l : Fin (repeats m i)) (inst : Fin (J m i)) (k : Fin spec.srcGates.size)
          (l' : Fin (repeats m i)) (inst' : Fin (J m i)) (t : Fin spec.N)
  | tmpl2 (l : Fin (repeats m i)) (inst : Fin (J m i)) (k : Fin spec.srcGates.size)
          (l' : Fin (repeats m i)) (inst' : Fin (J m i)) (t : Fin spec.N)
  | tmplRead (c : Fin (S m)) (l : Fin (repeats m i))
             (l' : Fin (repeats m i)) (inst' : Fin (J m i)) (t : Fin spec.N)
  | layerF (s : Fin (depth m - 6)) (c : Fin (S m)) (l : Fin (repeats m i)) (reg : Fin (U m i))
  | layerG (s : Fin (depth m - 6)) (c : Fin (S m)) (l : Fin (repeats m i)) (reg : Fin (U m i))
  | finalRead (c : Fin (S m)) (l : Fin (repeats m i)) (reg : Fin (U m i))
  | freeRead (c : Fin (S m)) (l : Fin (repeats m i)) (reg : Fin (U m i))
  | diagPiece (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i))
              (j : Fin (W m i / repeats m i + 1))
  | diagFree (c : Fin (S m)) (l : Fin (repeats m i)) (j : Fin (U m i / repeats m i + 1))
  | gap (y : Fin (rows m)) (l : Fin (repeats m i)) (d : Fin (rowLength m i))
  | top (d : Fin (R m i + 1))
  deriving DecidableEq

private abbrev ParamIdxSum (m : ℕ) (i : Fin 8) (spec : TemplateSpec) :=
  Unit ⊕
  (Fin (repeats m i) × Fin (J m i) × Fin spec.srcGates.size × Fin (repeats m i) × Fin (J m i) × Fin spec.N) ⊕
  (Fin (repeats m i) × Fin (J m i) × Fin spec.srcGates.size × Fin (repeats m i) × Fin (J m i) × Fin spec.N) ⊕
  (Fin (S m) × Fin (repeats m i) × Fin (repeats m i) × Fin (J m i) × Fin spec.N) ⊕
  (Fin (depth m - 6) × Fin (S m) × Fin (repeats m i) × Fin (U m i)) ⊕
  (Fin (depth m - 6) × Fin (S m) × Fin (repeats m i) × Fin (U m i)) ⊕
  (Fin (S m) × Fin (repeats m i) × Fin (U m i)) ⊕
  (Fin (S m) × Fin (repeats m i) × Fin (U m i)) ⊕
  (Fin (S m) × Fin (tail m + 1) × Fin (repeats m i) × Fin (W m i / repeats m i + 1)) ⊕
  (Fin (S m) × Fin (repeats m i) × Fin (U m i / repeats m i + 1)) ⊕
  (Fin (rows m) × Fin (repeats m i) × Fin (rowLength m i)) ⊕
  Fin (R m i + 1)

private def paramIdxEquiv (m : ℕ) (i : Fin 8) (spec : TemplateSpec) :
    ParamIdx m i spec ≃ ParamIdxSum m i spec where
  toFun
    | .eps => Sum.inl ()
    | .tmpl1 l inst k l' inst' t => Sum.inr (Sum.inl (l, inst, k, l', inst', t))
    | .tmpl2 l inst k l' inst' t => Sum.inr (Sum.inr (Sum.inl (l, inst, k, l', inst', t)))
    | .tmplRead c l l' inst' t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, l', inst', t))))
    | .layerF s c l reg => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, c, l, reg)))))
    | .layerG s c l reg => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, c, l, reg))))))
    | .finalRead c l reg => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, reg)))))))
    | .freeRead c l reg => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, reg))))))))
    | .diagPiece c step l j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, step, l, j)))))))))
    | .diagFree c l j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, j))))))))))
    | .gap y l d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, l, d)))))))))))
    | .top d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr d))))))))))
  invFun
    | Sum.inl () => .eps
    | Sum.inr (Sum.inl (l, inst, k, l', inst', t)) => .tmpl1 l inst k l' inst' t
    | Sum.inr (Sum.inr (Sum.inl (l, inst, k, l', inst', t))) => .tmpl2 l inst k l' inst' t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, l', inst', t)))) => .tmplRead c l l' inst' t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, c, l, reg))))) => .layerF s c l reg
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, c, l, reg)))))) => .layerG s c l reg
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, reg))))))) => .finalRead c l reg
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, reg)))))))) => .freeRead c l reg
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, step, l, j))))))))) => .diagPiece c step l j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, l, j)))))))))) => .diagFree c l j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, l, d))))))))))) => .gap y l d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr d)))))))))) => .top d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | x | x | x | x | x | x | x | x | x | x | x <;> rfl

instance instFintypeParamIdx (m : ℕ) (i : Fin 8) (spec : TemplateSpec) :
    Fintype (ParamIdx m i spec) :=
  Fintype.ofEquiv _ (paramIdxEquiv m i spec).symm

/-! ## Section 3: Affine Copy Selector `θ_l = α * 2^l + β` & `BasePolyForm` -/

/-- Copy selector `θ α β l = α * 2^l + β : ℝ`. -/
def theta (α β : ℝ) (l : ℕ) : ℝ := α * (2 : ℝ) ^ l + β

/-- Lift a real polynomial `p : ℝ[X]` into `(Param σ)[X]`. -/
abbrev liftP {σ : Type*} (p : ℝ[X]) : (Param σ)[X] :=
  p.map (MvPolynomial.C : ℝ →+* Param σ)

lemma natDegree_liftP_le {σ : Type*} (p : ℝ[X]) : (liftP (σ := σ) p).natDegree ≤ p.natDegree :=
  natDegree_map_le

/-- Polynomial `p(X^d)` over `ℝ[X]`. -/
def compXpow (p : ℝ[X]) (d : ℕ) : ℝ[X] := p.comp (X ^ d)

lemma natDegree_compXpow_le (p : ℝ[X]) (d : ℕ) :
    (compXpow p d).natDegree ≤ p.natDegree * d := by
  unfold compXpow
  exact (natDegree_comp_le).trans (Nat.mul_le_mul_left _ (natDegree_X_pow_le d))

lemma liftP_compXpow_mem {σ : Type*} {V : Register (Param σ)} {d K : ℕ}
    (hZ : ∀ j ≤ K, ((X : (Param σ)[X]) ^ d) ^ j ∈ V)
    {p : ℝ[X]} (hp : p.natDegree ≤ K) :
    liftP (σ := σ) (compXpow p d) ∈ V := by
  have heq : compXpow p d = ∑ j ∈ Finset.range (K + 1), C (p.coeff j) * (X ^ d) ^ j := by
    unfold compXpow
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range (K + 1) :=
      Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => by simp
    · intro j _ hj
      have hgt : p.natDegree < j := by
        simp only [Finset.mem_range] at hj; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  rw [heq, liftP, Polynomial.map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjK : j ≤ K := by simp only [Finset.mem_range] at hj; omega
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
      ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (hZ j hjK)

/-- A family `f : Fin M → ℝ[X]` is `BasePolyForm M D B` if there exist polynomials `P : ℕ → ℝ[X]`
with `(P j).natDegree * M < B ∨ P j = 0` such that for all `l : Fin M`,
`f l = X^l * ∑_{j ≤ D} (2^l)^j * (P j)(X^M)`. -/
def BasePolyForm (M D B : ℕ) (f : Fin M → ℝ[X]) : Prop :=
  ∃ P : ℕ → ℝ[X],
    (∀ j ≤ D, (P j).natDegree * M < B ∨ P j = 0) ∧
    ∀ l : Fin M, f l = X ^ l.val * ∑ j ∈ Finset.range (D + 1), C (((2 : ℝ) ^ l.val) ^ j) * compXpow (P j) M

lemma BasePolyForm.zero (M D B : ℕ) : BasePolyForm M D B (fun _ => 0) :=
  ⟨fun _ => 0, fun _ _ => Or.inr rfl, fun l => by simp [compXpow]⟩

private lemma max_mul_right_lt {a b c d : ℕ} (ha : a * c < d) (hb : b * c < d) :
    max a b * c < d := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma max_mul_right_le {a b c d : ℕ} (ha : a * c ≤ d) (hb : b * c ≤ d) :
    max a b * c ≤ d := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma BasePolyForm.monomial {M D B e : ℕ} (hM : M ∣ e) (he : e < B) :
    BasePolyForm M D B (fun l : Fin M => X ^ (l.val + e)) := by
  obtain ⟨q, rfl⟩ := hM
  refine ⟨fun j => if j = 0 then X ^ q else 0, fun j _ => ?_, fun l => ?_⟩
  · dsimp only; split_ifs
    · left
      calc ((X : ℝ[X]) ^ q).natDegree * M ≤ q * M := Nat.mul_le_mul_right _ (natDegree_X_pow_le q)
        _ = M * q := mul_comm q M
        _ < B := he
    · right; rfl
  · rw [Finset.sum_eq_single 0]
    · simp [compXpow, pow_add, ← pow_mul, mul_comm M q]
    · intro j _ hj0; simp [hj0, compXpow]
    · intro h0; simp at h0

lemma BasePolyForm.add {M D B : ℕ} {f g : Fin M → ℝ[X]}
    (hf : BasePolyForm M D B f) (hg : BasePolyForm M D B g) :
    BasePolyForm M D B (fun l => f l + g l) := by
  obtain ⟨P, hPdeg, hPf⟩ := hf
  obtain ⟨Q, hQdeg, hQg⟩ := hg
  refine ⟨fun j => P j + Q j, fun j hj => ?_, fun l => ?_⟩
  · dsimp only; rcases hPdeg j hj with hP | hP <;> rcases hQdeg j hj with hQ | hQ
    · left
      exact (Nat.mul_le_mul_right M (natDegree_add_le (P j) (Q j))).trans_lt
        (max_mul_right_lt hP hQ)
    · rw [hQ, add_zero]; exact Or.inl hP
    · rw [hP, zero_add]; exact Or.inl hQ
    · rw [hP, hQ, add_zero]; exact Or.inr rfl
  · dsimp only; rw [hPf l, hQg l, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [compXpow, mul_add]

lemma BasePolyForm.sum {M D B : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin M → ℝ[X])
    (hf : ∀ a ∈ s, BasePolyForm M D B (f a)) :
    BasePolyForm M D B (fun l => ∑ a ∈ s, f a l) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using BasePolyForm.zero M D B
  | @insert a s ha ih =>
    have h1 : BasePolyForm M D B (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : BasePolyForm M D B (fun l => ∑ b ∈ s, f b l) :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun l => ∑ b ∈ insert a s, f b l) = (fun l => f a l + ∑ b ∈ s, f b l) := by
      funext l; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma BasePolyForm.smul_real {M D B : ℕ} {f : Fin M → ℝ[X]} (c : ℝ)
    (hf : BasePolyForm M D B f) :
    BasePolyForm M D B (fun l => C c * f l) := by
  obtain ⟨P, hPdeg, hPf⟩ := hf
  refine ⟨fun j => C c * P j, fun j hj => ?_, fun l => ?_⟩
  · dsimp only; rcases hPdeg j hj with hP | hP
    · left
      exact (Nat.mul_le_mul_right M (natDegree_C_mul_le c (P j))).trans_lt hP
    · rw [hP, mul_zero]; exact Or.inr rfl
  · dsimp only; rw [hPf l, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [compXpow]; ring

lemma BasePolyForm.weaken {M D₁ D₂ B₁ B₂ : ℕ} {f : Fin M → ℝ[X]}
    (hf : BasePolyForm M D₁ B₁ f) (hD : D₁ ≤ D₂) (hB : B₁ ≤ B₂) :
    BasePolyForm M D₂ B₂ f := by
  obtain ⟨P, hPdeg, hPf⟩ := hf
  refine ⟨fun j => if j ≤ D₁ then P j else 0, fun j _ => ?_, fun l => ?_⟩
  · dsimp only; split_ifs with hj
    · rcases hPdeg j hj with hP | hP
      · exact Or.inl (lt_of_lt_of_le hP hB)
      · exact Or.inr hP
    · exact Or.inr rfl
  · rw [hPf l]
    congr 1
    symm
    rw [← Finset.sum_subset (Finset.range_mono (by omega : D₁ + 1 ≤ D₂ + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j ≤ D₁ := by simp only [Finset.mem_range] at hj; omega
      simp [hj1]
    · intro j _ hj
      have hj1 : ¬ j ≤ D₁ := by simp only [Finset.mem_range] at hj; omega
      simp [hj1, compXpow]

lemma BasePolyForm.mul_affine {M D B dA : ℕ} {f : Fin M → ℝ[X]} (α β : ℝ)
    (A Dp : ℝ[X]) (hA : A.natDegree * M ≤ dA) (hDp : Dp.natDegree * M ≤ dA)
    (hf : BasePolyForm M D B f) :
    BasePolyForm M (D + 1) (B + dA)
      (fun l => (C (theta α β l.val) * compXpow A M + C (1 - theta α β l.val) * compXpow Dp M) * f l) := by
  obtain ⟨P, hPdeg, hPf⟩ := hf
  set Q0 : ℝ[X] := C β * A + C (1 - β) * Dp
  set Q1 : ℝ[X] := C α * A - C α * Dp
  have hQ0_deg : Q0.natDegree * M ≤ dA := by
    have h1 : Q0.natDegree ≤ max A.natDegree Dp.natDegree :=
      (natDegree_add_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))
    exact (Nat.mul_le_mul_right M h1).trans (max_mul_right_le hA hDp)
  have hQ1_deg : Q1.natDegree * M ≤ dA := by
    have h1 : Q1.natDegree ≤ max A.natDegree Dp.natDegree :=
      (natDegree_sub_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))
    exact (Nat.mul_le_mul_right M h1).trans (max_mul_right_le hA hDp)
  let Rpoly : ℕ → ℝ[X] := fun j =>
    (if j ≤ D then Q0 * P j else 0) + (if 1 ≤ j then Q1 * P (j - 1) else 0)
  have hmul_deg : ∀ (Q R' : ℝ[X]), Q.natDegree * M ≤ dA →
      (R'.natDegree * M < B ∨ R' = 0) → (Q * R').natDegree * M < B + dA ∨ Q * R' = 0 := by
    intro Q R' hQ hR'
    rcases hR' with hR' | rfl
    · left
      calc (Q * R').natDegree * M
          ≤ (Q.natDegree + R'.natDegree) * M := Nat.mul_le_mul_right M natDegree_mul_le
        _ = Q.natDegree * M + R'.natDegree * M := Nat.add_mul _ _ _
        _ < B + dA := by omega
    · right; simp
  refine ⟨Rpoly, fun j hj => ?_, fun l => ?_⟩
  · have h1 : (if j ≤ D then Q0 * P j else 0).natDegree * M < B + dA ∨
        (if j ≤ D then Q0 * P j else 0) = 0 := by
      split_ifs with hjd
      · exact hmul_deg Q0 (P j) hQ0_deg (hPdeg j hjd)
      · exact Or.inr rfl
    have h2 : (if 1 ≤ j then Q1 * P (j - 1) else 0).natDegree * M < B + dA ∨
        (if 1 ≤ j then Q1 * P (j - 1) else 0) = 0 := by
      split_ifs with hj1
      · exact hmul_deg Q1 (P (j - 1)) hQ1_deg (hPdeg (j - 1) (by omega))
      · exact Or.inr rfl
    dsimp only [Rpoly]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left
      exact (Nat.mul_le_mul_right M (natDegree_add_le _ _)).trans_lt
        (max_mul_right_lt h1 h2)
    · rw [h2, add_zero]; exact Or.inl h1
    · rw [h1, zero_add]; exact Or.inl h2
    · rw [h1, h2, add_zero]; exact Or.inr rfl
  · have hlin : C (theta α β l.val) * compXpow A M + C (1 - theta α β l.val) * compXpow Dp M =
        compXpow Q0 M + C ((2 : ℝ) ^ l.val) * compXpow Q1 M := by
      simp only [theta, Q0, Q1, compXpow, Polynomial.add_comp, Polynomial.sub_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.one_comp, map_add, map_sub, map_mul, map_one]
      ring
    dsimp only; rw [hlin, hPf l, mul_left_comm]
    congr 1
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    have hS0 : ∑ j ∈ Finset.range (D + 1), compXpow Q0 M * (C (((2 : ℝ) ^ l.val) ^ j) * compXpow (P j) M) =
        ∑ j ∈ Finset.range (D + 1 + 1),
          C (((2 : ℝ) ^ l.val) ^ j) * compXpow (if j ≤ D then Q0 * P j else 0) M := by
      symm
      rw [Finset.sum_range_succ]
      simp only [show ¬ (D + 1 ≤ D) by omega, ↓reduceIte, compXpow, Polynomial.zero_comp,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjD : j ≤ D := by simp only [Finset.mem_range] at hj; omega
      simp only [hjD, ↓reduceIte, Polynomial.mul_comp]; ring
    have hS1 : ∑ j ∈ Finset.range (D + 1), C ((2 : ℝ) ^ l.val) * compXpow Q1 M *
          (C (((2 : ℝ) ^ l.val) ^ j) * compXpow (P j) M) =
        ∑ j ∈ Finset.range (D + 1 + 1),
          C (((2 : ℝ) ^ l.val) ^ j) * compXpow (if 1 ≤ j then Q1 * P (j - 1) else 0) M := by
      symm
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, compXpow, Polynomial.zero_comp,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        Polynomial.mul_comp, pow_succ, map_mul]
      ring
    rw [hS0, hS1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Rpoly, compXpow, Polynomial.add_comp, mul_add]

lemma BasePolyForm.mul_theta {M D B : ℕ} {f : Fin M → ℝ[X]} (α β : ℝ)
    (hf : BasePolyForm M D B f) :
    BasePolyForm M (D + 1) B (fun l => C (theta α β l.val) * f l) := by
  have h1 := hf.mul_affine (dA := 0) α β 1 0 (by simp) (by simp)
  simpa [compXpow] using h1

lemma BasePolyForm.mul_one_sub_theta {M D B : ℕ} {f : Fin M → ℝ[X]} (α β : ℝ)
    (hf : BasePolyForm M D B f) :
    BasePolyForm M (D + 1) B (fun l => C (1 - theta α β l.val) * f l) := by
  have h1 := hf.mul_affine (dA := 0) α β 0 1 (by simp) (by simp)
  simpa [compXpow] using h1

/-! ## Section 4: Stage 0 — Fixed Powers, `Z₀` Powers, and Diagonal Basis -/

/-- Binary-power register `V₀` containing:
- `X^(2^j)` for all `j ≤ Nat.log 2 (R m i)`,
- `X^0 .. X^{A₀ m i}`,
- `(X^{M₀ m i})^0 .. (X^{M₀ m i})^{512}`,
- `(X^{repeats m i})^0 .. (X^{repeats m i})^{W m i / repeats m i}`,
- `u_j = (X^{repeats m i})^j * ∑_{l'<M} X^{l'}` for `j ≤ W m i / repeats m i`. -/
structure Stage0Data (m : ℕ) (i : Fin 8) (spec : TemplateSpec) where
  V : Register (Param (ParamIdx m i spec))
  gates : ℕ
  reach : Reachable (R m i) (MvPolynomial.X .eps) (start _) V gates
  gates_le : gates ≤ A₀ m i + (2 * depth m + 64) + 512 + 2 * (W m i / repeats m i) + 2
  one_mem : (1 : (Param (ParamIdx m i spec))[X]) ∈ V
  pow2_mem : ∀ j ≤ Nat.log 2 (R m i),
    ((X : (Param (ParamIdx m i spec))[X]) ^ (2 ^ j)) ∈ V
  A0_mem : ∀ j ≤ A₀ m i, ((X : (Param (ParamIdx m i spec))[X]) ^ j) ∈ V
  Z0_mem : ∀ j ≤ 512, (((X : (Param (ParamIdx m i spec))[X]) ^ (M₀ m i)) ^ j) ∈ V
  ZM_mem : ∀ j ≤ W m i / repeats m i,
    (((X : (Param (ParamIdx m i spec))[X]) ^ (repeats m i)) ^ j) ∈ V
  diag_mem : ∀ j ≤ W m i / repeats m i,
    (((X : (Param (ParamIdx m i spec))[X]) ^ (repeats m i)) ^ j *
      ∑ l' ∈ Finset.range (repeats m i), (X : (Param (ParamIdx m i spec))[X]) ^ l') ∈ V

/-- Build `Stage0Data` from `Setup m i`. -/
theorem build_stage0 {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) : Nonempty (Stage0Data m i spec) := by
  let K := Nat.log 2 (R m i)
  have hR_pos : 0 < R m i := by have := h.free_cap1; omega
  have h2K : 2 ^ K ≤ R m i := Nat.pow_log_le_self 2 (by omega)
  have hK_le : K ≤ 2 * depth m + 64 := by
    have hlt : K < 2 * depth m + 64 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h.deg_pow2
    omega
  obtain ⟨V1, hr1, hpow1⟩ := reachable_pow2 (r := R m i) (ε := MvPolynomial.X .eps)
    (X_mem_start (Param (ParamIdx m i spec))) K h2K
  have hA0_le_R : A₀ m i ≤ R m i := by
    have h1 : A₀ m i ≤ n₇ m i := by
      unfold A₀ n₇ N
      have hle : (table i).width 0 ≤ ∑ j : Fin 7, (table i).width j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      exact Nat.mul_le_mul_right _ hle
    have h2 : n₇ m i ≤ U m i := by unfold U; omega
    have h3 : U m i ≤ capacity m i := U_le_capacity h
    have h4 := h.free_cap1
    omega
  obtain ⟨V2, hr2, hA0⟩ := reachable_powers_seq (r := R m i) (ε := MvPolynomial.X .eps)
    (hr1.le (one_mem_start _)) (hr1.le (X_mem_start _)) (A₀ m i)
    (by simpa [natDegree_X] using hA0_le_R)
  have hM0_le_A0 : M₀ m i ≤ A₀ m i := by
    unfold A₀
    have hw0 : 1 ≤ (table i).width 0 := by fin_cases i <;> decide
    simpa using Nat.mul_le_mul_right (M₀ m i) hw0
  have hZ0_deg : 512 * ((X : (Param (ParamIdx m i spec))[X]) ^ M₀ m i).natDegree ≤ R m i :=
    (Nat.mul_le_mul_left 512 (natDegree_X_pow_le _)).trans h.z512_le
  obtain ⟨V3, hr3, hZ0⟩ := reachable_powers_seq (r := R m i) (ε := MvPolynomial.X .eps)
    (hr2.le (hr1.le (one_mem_start _))) (hA0 (M₀ m i) hM0_le_A0) 512 hZ0_deg
  have hM_le_M0 : repeats m i ≤ M₀ m i := by
    unfold M₀
    have hJpos : 1 ≤ J m i := Nat.pos_of_mul_pos_right h.room.starting.2.1
    simpa using Nat.mul_le_mul_right (repeats m i) hJpos
  have hZM_deg : (W m i / repeats m i) *
      ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i).natDegree ≤ R m i := by
    calc (W m i / repeats m i) * ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i).natDegree
        ≤ (W m i / repeats m i) * repeats m i := Nat.mul_le_mul_left _ (natDegree_X_pow_le _)
      _ ≤ W m i := Nat.div_mul_le_self _ _
      _ ≤ R m i := by have := h.baseSub_le; omega
  obtain ⟨V4, hr4, hZM⟩ := reachable_powers_seq (r := R m i) (ε := MvPolynomial.X .eps)
    (hr3.le (hr2.le (hr1.le (one_mem_start _))))
    (hr3.le (hA0 (repeats m i) (hM_le_M0.trans hM0_le_A0)))
    (W m i / repeats m i) hZM_deg
  set diagSum : (Param (ParamIdx m i spec))[X] :=
    ∑ l' ∈ Finset.range (repeats m i), (X : (Param (ParamIdx m i spec))[X]) ^ l'
  have hdiagSum_mem : diagSum ∈ V4 := by
    refine Submodule.sum_mem _ fun l' hl' => ?_
    have hl'_le : l' ≤ A₀ m i := (Nat.le_of_lt (Finset.mem_range.mp hl')).trans
      (hM_le_M0.trans hM0_le_A0)
    exact hr4.le (hr3.le (hA0 l' hl'_le))
  have hdiagSum_deg : diagSum.natDegree ≤ repeats m i := by
    refine natDegree_sum_le_of_forall_le _ _ fun l' hl' => ?_
    exact (natDegree_X_pow_le l').trans (Nat.le_of_lt (Finset.mem_range.mp hl'))
  have hdiag_build : ∀ t ≤ W m i / repeats m i + 1,
      ∃ Wd : Register (Param (ParamIdx m i spec)),
        Reachable (R m i) (MvPolynomial.X .eps) V4 Wd t ∧
        ∀ j < t, (((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ j * diagSum) ∈ Wd := by
    intro t ht
    induction t with
    | zero => exact ⟨V4, .refl V4, fun j hj => by omega⟩
    | succ t' ih =>
      obtain ⟨Wd, hrd, hmemd⟩ := ih (by omega)
      have hcap : ((((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t') * diagSum).natDegree ≤ R m i := by
        refine natDegree_mul_le.trans ?_
        have h1 : (((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t').natDegree ≤
            t' * repeats m i := by
          rw [← pow_mul, mul_comm]; exact natDegree_X_pow_le _
        have h2 : t' * repeats m i ≤ W m i := by
          calc t' * repeats m i ≤ (W m i / repeats m i) * repeats m i :=
                Nat.mul_le_mul_right _ (by omega)
            _ ≤ W m i := Nat.div_mul_le_self _ _
        have h3 := h.baseSub_le
        omega
      refine ⟨adjoin Wd ((((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t') * diagSum),
        hrd.trans (.single_gate (hrd.le (hZM t' (by omega))) (hrd.le hdiagSum_mem) hcap),
        fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact new_mem _ _
      · exact old_mem (hmemd j hlt)
  obtain ⟨V5, hr5, hdiag⟩ := hdiag_build (W m i / repeats m i + 1) le_rfl
  exact ⟨{
    V := V5
    gates := K + A₀ m i + 512 + W m i / repeats m i + (W m i / repeats m i + 1)
    reach := (((hr1.trans hr2).trans hr3).trans hr4).trans hr5
    gates_le := by omega
    one_mem := hr5.le (hr4.le (hr3.le (hr2.le (hr1.le (one_mem_start _)))))
    pow2_mem := fun j hj => hr5.le (hr4.le (hr3.le (hr2.le (hpow1 j hj))))
    A0_mem := fun j hj => hr5.le (hr4.le (hr3.le (hA0 j hj)))
    Z0_mem := fun j hj => hr5.le (hr4.le (hZ0 j hj))
    ZM_mem := fun j hj => hr5.le (hZM j hj)
    diag_mem := fun j hj => hdiag j (by omega)
  }⟩

lemma reachable_monomial_from_stage0 {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (s0 : Stage0Data m i spec)
    {V : Register (Param (ParamIdx m i spec))} (hV : s0.V ≤ V)
    (e : ℕ) (he : e ≤ R m i) :
    ∃ (W : Register (Param (ParamIdx m i spec))) (n : ℕ),
      n ≤ 2 * depth m + 65 ∧
      Reachable (R m i) (MvPolynomial.X .eps) V W n ∧
      ((X : (Param (ParamIdx m i spec))[X]) ^ e) ∈ W := by
  let K := Nat.log 2 (R m i) + 1
  have hR_pos : 0 < R m i := by have := h.free_cap1; omega
  have hlt : e < 2 ^ K := lt_of_le_of_lt he (Nat.lt_pow_succ_log_self (by decide) (R m i))
  have hK_le : K ≤ 2 * depth m + 65 := by
    have hlog : Nat.log 2 (R m i) < 2 * depth m + 64 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h.deg_pow2
    omega
  obtain ⟨W, n, hn, hr, hm⟩ := reachable_monomial_of_pow2 (r := R m i) (ε := MvPolynomial.X .eps)
    (hV s0.one_mem) K (fun j hj => hV (s0.pow2_mem j (by omega))) e hlt he
  exact ⟨W, n, hn.trans hK_le, hr, hm⟩

/-! ## Section 5: Stage 1 — Template Layers 0..6 (`tmplReg`) -/

def tmplA (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ) (l k : ℕ) : ℝ[X] :=
  let sg := spec.srcGates.getD k ⟨0, [], [], [], []⟩
  let tg := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
  C (theta α β l) * compXpow (polyOfList sg.A1) (M₀ m i) +
    C (1 - theta α β l) * compXpow (polyOfList tg.D1) (M₀ m i)

def tmplD (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ) (l k : ℕ) : ℝ[X] :=
  let sg := spec.srcGates.getD k ⟨0, [], [], [], []⟩
  let tg := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
  C (theta α β l) * compXpow (polyOfList sg.A2) (M₀ m i) +
    C (1 - theta α β l) * compXpow (polyOfList tg.D2) (M₀ m i)

def tmplReg (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ)
    (idx : ℕ) (l : Fin (repeats m i)) (inst : Fin (J m i)) :
    (Param (ParamIdx m i spec))[X] :=
  if idx < spec.w 0 then
    (X : (Param (ParamIdx m i spec))[X]) ^ (l.val + inst.val * repeats m i + idx * M₀ m i)
  else
    let k := idx - spec.w 0
    if hk : k < spec.srcGates.size then
      let sg := spec.srcGates[k]
      let tg := spec.tgtGates.getD k ⟨0, [], [], [], []⟩
      let F : (Param (ParamIdx m i spec))[X] :=
        (∑ t ∈ Finset.range sg.nPrev,
          if ht : t < idx then
            C (MvPolynomial.C (theta α β l.val * ((sg.a1.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t ∈ Finset.range tg.nPrev,
          if ht : t < idx then
            C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b1.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t : Fin spec.N,
          if ht : t.val < tg.nPrev ∧ t.val < idx then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
              (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else 0)
      let G : (Param (ParamIdx m i spec))[X] :=
        (∑ t ∈ Finset.range sg.nPrev,
          if ht : t < idx then
            C (MvPolynomial.C (theta α β l.val * ((sg.a2.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t ∈ Finset.range tg.nPrev,
          if ht : t < idx then
            C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b2.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t : Fin spec.N,
          if ht : t.val < tg.nPrev ∧ t.val < idx then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
              (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else 0)
      corrected (MvPolynomial.X .eps)
        (liftP (tmplA m i spec α β l.val k))
        (liftP (tmplD m i spec α β l.val k))
        F G
    else 0
termination_by idx

lemma natDegree_tmplReg_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (α β : ℝ) (idx : ℕ) (hidx : idx < spec.N)
    (l : Fin (repeats m i)) (inst : Fin (J m i)) :
    (tmplReg m i spec α β idx l inst).natDegree < spec.d (layerOf spec idx) * M₀ m i := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  induction idx using Nat.strong_induction_on generalizing l inst with
  | ind idx ih =>
    rw [tmplReg]
    by_cases hw0 : idx < spec.w 0
    · simp only [hw0, ↓reduceIte]
      rw [layerOf_lt_w0 hdeg hw0, hdeg.d0_eq]
      have h1 : l.val + inst.val * repeats m i + idx * M₀ m i < spec.w 0 * M₀ m i := by
        have hM : l.val < repeats m i := l.isLt
        have hJ : inst.val < J m i := inst.isLt
        have hinner : l.val + inst.val * repeats m i < M₀ m i := by
          unfold M₀
          have : (inst.val + 1) * repeats m i ≤ J m i * repeats m i :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have houter : (idx + 1) * M₀ m i ≤ spec.w 0 * M₀ m i :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      exact (natDegree_X_pow_le _).trans_lt h1
    · simp only [hw0, ↓reduceIte]
      have hk : idx - spec.w 0 < spec.srcGates.size := by have := hwf.1; omega
      have hk' : idx - spec.w 0 < spec.tgtGates.size := by rw [hwf.2.1]; exact hk
      simp only [hk, ↓reduceDIte]
      obtain ⟨s, hlay, hlo, hhi⟩ := layerOf_spec hdeg (by omega) hidx
      rw [hlay]
      have hgb := hdeg.gate_bounds (idx - spec.w 0) hk hk' s (by omega) (by omega)
      have htg_eq : spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩ =
          spec.tgtGates[idx - spec.w 0] := by simp [Array.getD, hk']
      have hsg_eq : spec.srcGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩ =
          spec.srcGates[idx - spec.w 0] := by simp [Array.getD, hk]
      set dPrev := spec.d s.castSucc * M₀ m i
      set dCurr := spec.d s.succ * M₀ m i
      have h2prev : 2 * dPrev ≤ dCurr := by
        dsimp only [dPrev, dCurr]
        have := hdeg.d_double s
        calc 2 * (spec.d s.castSucc * M₀ m i) = (2 * spec.d s.castSucc) * M₀ m i := by ring
          _ ≤ spec.d s.succ * M₀ m i := Nat.mul_le_mul_right _ this
      have hprev_pos : 0 < dPrev := by
        have hd_pos : 0 < spec.d s.castSucc := by
          have := hdeg.d_le_of_le (Fin.zero_le s.castSucc)
          rw [hdeg.d0_eq] at this
          have := hdeg.w0_pos; omega
        exact Nat.mul_pos hd_pos hM0_pos
      have hcurr_pos : 0 < dCurr := by omega
      have hreg_lt : ∀ t (ht : t < idx), t < spec.Ns s.castSucc →
          ∀ l' inst', (tmplReg m i spec α β t l' inst').natDegree < dPrev := by
        intro t ht hts l' inst'
        have h1 := ih t ht (lt_trans ht hidx) l' inst'
        have h2 : spec.d (layerOf spec t) ≤ spec.d s.castSucc :=
          hdeg.d_le_of_le (layerOf_mono_lt hdeg hts)
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      have hA_deg : (liftP (σ := ParamIdx m i spec) (tmplA m i spec α β l.val (idx - spec.w 0))).natDegree ≤
          (spec.d s.succ - spec.d s.castSucc) * M₀ m i := by
        refine (natDegree_liftP_le _).trans ?_
        unfold tmplA; rw [hsg_eq, htg_eq]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_compXpow_le _ _).trans
            (Nat.mul_le_mul_right _ ((natDegree_polyOfList_le _).trans hgb.2.2.1)))
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_compXpow_le _ _).trans
            (Nat.mul_le_mul_right _ ((natDegree_polyOfList_le _).trans hgb.2.2.2.2.1)))
      have hD_deg : (liftP (σ := ParamIdx m i spec) (tmplD m i spec α β l.val (idx - spec.w 0))).natDegree ≤
          (spec.d s.succ - spec.d s.castSucc) * M₀ m i := by
        refine (natDegree_liftP_le _).trans ?_
        unfold tmplD; rw [hsg_eq, htg_eq]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_compXpow_le _ _).trans
            (Nat.mul_le_mul_right _ ((natDegree_polyOfList_le _).trans hgb.2.2.2.1)))
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_compXpow_le _ _).trans
            (Nat.mul_le_mul_right _ ((natDegree_polyOfList_le _).trans hgb.2.2.2.2.2)))
      have hFG_bound : ∀ (p1 p2 p3 : (Param (ParamIdx m i spec))[X]),
          p1.natDegree ≤ dPrev - 1 → p2.natDegree ≤ dPrev - 1 → p3.natDegree ≤ dPrev - 1 →
          (p1 + p2 + p3).natDegree ≤ dPrev - 1 := fun p1 p2 p3 h1 h2 h3 =>
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
      have hF_deg : ((∑ t ∈ Finset.range (spec.srcGates[idx - spec.w 0]).nPrev,
          if ht : t < idx then
            C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[idx - spec.w 0]).a1.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t ∈ Finset.range (spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩).nPrev,
          if ht : t < idx then
            C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t : Fin spec.N,
          if ht : t.val < (spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
              (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨idx - spec.w 0, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else 0)).natDegree ≤ dPrev - 1 := by
        apply hFG_bound
        · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
          split_ifs with hti
          · have hts : t < spec.Ns s.castSucc := lt_of_lt_of_le (Finset.mem_range.mp ht) hgb.1
            exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (hreg_lt t hti hts l inst))
          · simp
        · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
          split_ifs with hti
          · rw [htg_eq] at ht
            have hts : t < spec.Ns s.castSucc := lt_of_lt_of_le (Finset.mem_range.mp ht) hgb.2.1
            exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (hreg_lt t hti hts l inst))
          · simp
        · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
          rw [htg_eq]
          split_ifs with hti
          · have hts : t.val < spec.Ns s.castSucc := lt_of_lt_of_le hti.1 hgb.2.1
            refine natDegree_sum_le_of_forall_le _ _ fun l' _ =>
              natDegree_sum_le_of_forall_le _ _ fun inst' _ =>
                (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (hreg_lt t.val hti.2 hts l' inst'))
          · simp
      have hG_deg : ((∑ t ∈ Finset.range (spec.srcGates[idx - spec.w 0]).nPrev,
          if ht : t < idx then
            C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[idx - spec.w 0]).a2.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t ∈ Finset.range (spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩).nPrev,
          if ht : t < idx then
            C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
              tmplReg m i spec α β t l inst
          else 0) +
        (∑ t : Fin spec.N,
          if ht : t.val < (spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
              (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨idx - spec.w 0, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else 0)).natDegree ≤ dPrev - 1 := by
        apply hFG_bound
        · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
          split_ifs with hti
          · have hts : t < spec.Ns s.castSucc := lt_of_lt_of_le (Finset.mem_range.mp ht) hgb.1
            exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (hreg_lt t hti hts l inst))
          · simp
        · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
          split_ifs with hti
          · rw [htg_eq] at ht
            have hts : t < spec.Ns s.castSucc := lt_of_lt_of_le (Finset.mem_range.mp ht) hgb.2.1
            exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (hreg_lt t hti hts l inst))
          · simp
        · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
          rw [htg_eq]
          split_ifs with hti
          · have hts : t.val < spec.Ns s.castSucc := lt_of_lt_of_le hti.1 hgb.2.1
            refine natDegree_sum_le_of_forall_le _ _ fun l' _ =>
              natDegree_sum_le_of_forall_le _ _ fun inst' _ =>
                (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (hreg_lt t.val hti.2 hts l' inst'))
          · simp
      have hdiff_add : (spec.d s.succ - spec.d s.castSucc) * M₀ m i + (dPrev - 1) ≤ dCurr - 1 := by
        have hle : spec.d s.castSucc ≤ spec.d s.succ := by have := hdeg.d_double s; omega
        have hsub : (spec.d s.succ - spec.d s.castSucc) * M₀ m i + dPrev = dCurr := by
          dsimp only [dPrev, dCurr]; rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        omega
      have hcorr := natDegree_corrected_le (d := dCurr - 1) (MvPolynomial.X .eps) _ _ _ _
        (natDegree_mul_le.trans ((Nat.add_le_add hA_deg hF_deg).trans hdiff_add))
        (natDegree_mul_le.trans ((Nat.add_le_add hD_deg hG_deg).trans hdiff_add))
        (natDegree_mul_le.trans ((Nat.add_le_add hF_deg hG_deg).trans (by omega)))
      exact lt_of_le_of_lt hcorr (by omega)

lemma natDegree_tmplReg_lt_bCap6 {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (α β : ℝ) {idx : ℕ} (hidx : idx < spec.N)
    (l : Fin (repeats m i)) (inst : Fin (J m i)) :
    (tmplReg m i spec α β idx l inst).natDegree < bCap m i 6 := by
  have h1 := natDegree_tmplReg_lt h hwf hdeg α β idx hidx l inst
  have h2 : spec.d (layerOf spec idx) ≤ spec.cap :=
    (hdeg.d_le_of_le (Fin.le_last _)).trans hdeg.d6_le
  have h3 : spec.cap * M₀ m i = bCap m i 6 := by
    unfold bCap; rw [hdeg.cap_eq]; simp
  exact lt_of_lt_of_le h1 (by rw [← h3]; exact Nat.mul_le_mul_right _ h2)

/-- `baseVal` of `tmplReg` satisfies `BasePolyForm (repeats m i) (2 * layerOf) (d * M₀)`. -/
lemma baseVal_tmplReg_form {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (α β : ℝ) (idx : ℕ) (hidx : idx < spec.N) (inst : Fin (J m i)) :
    BasePolyForm (repeats m i) (2 * (layerOf spec idx).val) (spec.d (layerOf spec idx) * M₀ m i)
      (fun l => baseVal (tmplReg m i spec α β idx l inst)) := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    by_cases hw0 : idx < spec.w 0
    · rw [layerOf_lt_w0 hdeg hw0, hdeg.d0_eq]
      have heq : (fun l : Fin (repeats m i) => baseVal (tmplReg m i spec α β idx l inst)) =
          (fun l : Fin (repeats m i) => X ^ (l.val + (inst.val * repeats m i + idx * M₀ m i))) := by
        funext l
        rw [tmplReg]; simp only [hw0, ↓reduceIte, baseVal, Polynomial.map_pow, Polynomial.map_X,
          add_assoc]
      rw [heq]
      refine BasePolyForm.monomial ?_ ?_
      · refine dvd_add (dvd_mul_left _ _) ?_
        unfold M₀; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · have hJ : inst.val < J m i := inst.isLt
        have h1 : inst.val * repeats m i < M₀ m i := by
          unfold M₀; exact Nat.mul_lt_mul_of_pos_right hJ h.room.starting.1
        have h2 : (idx + 1) * M₀ m i ≤ spec.w 0 * M₀ m i := Nat.mul_le_mul_right _ (by omega)
        nlinarith
    · have hk : idx - spec.w 0 < spec.srcGates.size := by have := hwf.1; omega
      have hk' : idx - spec.w 0 < spec.tgtGates.size := by rw [hwf.2.1]; exact hk
      obtain ⟨s, hlay, hlo, hhi⟩ := layerOf_spec hdeg (by omega) hidx
      rw [hlay]
      have hgb := hdeg.gate_bounds (idx - spec.w 0) hk hk' s (by omega) (by omega)
      have htg_eq : spec.tgtGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩ =
          spec.tgtGates[idx - spec.w 0] := by simp [Array.getD, hk']
      have hsg_eq : spec.srcGates.getD (idx - spec.w 0) ⟨0, [], [], [], []⟩ =
          spec.srcGates[idx - spec.w 0] := by simp [Array.getD, hk]
      set sg := spec.srcGates[idx - spec.w 0]
      set tg := spec.tgtGates[idx - spec.w 0]
      have hbase_eq : (fun l : Fin (repeats m i) => baseVal (tmplReg m i spec α β idx l inst)) =
          fun l =>
            (C (theta α β l.val) * compXpow (compXpow (polyOfList sg.A1) (J m i)) (repeats m i) +
             C (1 - theta α β l.val) * compXpow (compXpow (polyOfList tg.D1) (J m i)) (repeats m i)) *
            (C (theta α β l.val) * (∑ t ∈ Finset.range sg.nPrev,
                if ht : t < idx then C ((sg.a1.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0) +
             C (1 - theta α β l.val) * (∑ t ∈ Finset.range tg.nPrev,
                if ht : t < idx then C ((tg.b1.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0)) +
            (C (theta α β l.val) * compXpow (compXpow (polyOfList sg.A2) (J m i)) (repeats m i) +
             C (1 - theta α β l.val) * compXpow (compXpow (polyOfList tg.D2) (J m i)) (repeats m i)) *
            (C (theta α β l.val) * (∑ t ∈ Finset.range sg.nPrev,
                if ht : t < idx then C ((sg.a2.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0) +
             C (1 - theta α β l.val) * (∑ t ∈ Finset.range tg.nPrev,
                if ht : t < idx then C ((tg.b2.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0)) := by
        funext l
        rw [tmplReg]; simp only [hw0, ↓reduceIte, hk, ↓reduceDIte, baseVal_corrected, baseVal_map_C]
        have hcomp_eq : ∀ p : ℝ[X], compXpow (compXpow p (J m i)) (repeats m i) = compXpow p (M₀ m i) := by
          intro p; simp only [compXpow, Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul, M₀, mul_comm (J m i) (repeats m i)]
        simp only [hcomp_eq, tmplA, tmplD, hsg_eq, htg_eq, baseVal, Polynomial.map_add, Polynomial.map_sum]
        have hzero3 : ∀ (f : Fin spec.N → (Param (ParamIdx m i spec))[X]),
            (∀ t, (f t).map (MvPolynomial.eval (0 : Point (ParamIdx m i spec))) = 0) →
            (∑ t : Fin spec.N, (f t).map (MvPolynomial.eval 0)) = 0 := fun f hf =>
          Finset.sum_eq_zero fun t _ => hf t
        have hsmul0 : ∀ (x : ParamIdx m i spec) (P : (Param (ParamIdx m i spec))[X]),
            ((MvPolynomial.X x : Param (ParamIdx m i spec)) • P).map (MvPolynomial.eval 0) = 0 := fun x P =>
          baseVal_smul_X_eq_zero x P
        have hz1 : (∑ t : Fin spec.N, (if ht : t.val < tg.nPrev ∧ t.val < idx then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨idx - spec.w 0, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else 0).map (MvPolynomial.eval 0)) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs
          · rw [Polynomial.map_sum]; refine Finset.sum_eq_zero fun l' _ => ?_
            rw [Polynomial.map_sum]; refine Finset.sum_eq_zero fun inst' _ => hsmul0 _ _
          · simp
        have hz2 : (∑ t : Fin spec.N, (if ht : t.val < tg.nPrev ∧ t.val < idx then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨idx - spec.w 0, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else 0).map (MvPolynomial.eval 0)) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs
          · rw [Polynomial.map_sum]; refine Finset.sum_eq_zero fun l' _ => ?_
            rw [Polynomial.map_sum]; refine Finset.sum_eq_zero fun inst' _ => hsmul0 _ _
          · simp
        rw [hz1, hz2, add_zero, add_zero]
        have hpull : ∀ (c : ℝ) (n : ℕ) (coef : List ℕ),
            (∑ t ∈ Finset.range n, (if ht : t < idx then
              C (MvPolynomial.C (c * ((coef.getD t 0 : ℕ) : ℝ))) * tmplReg m i spec α β t l inst
            else 0).map (MvPolynomial.eval 0)) =
            C c * ∑ t ∈ Finset.range n, if ht : t < idx then
              C ((coef.getD t 0 : ℕ) : ℝ) * (tmplReg m i spec α β t l inst).map (MvPolynomial.eval 0)
            else 0 := by
          intro c n coef
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs <;> simp [map_mul, mul_assoc]
        rw [hpull, hpull, hpull, hpull]
      rw [hbase_eq]
      have hterm_form : ∀ t (ht : t < idx), t < spec.Ns s.castSucc →
          BasePolyForm (repeats m i) (2 * s.castSucc.val) (spec.d s.castSucc * M₀ m i)
            (fun l => baseVal (tmplReg m i spec α β t l inst)) := by
        intro t ht hts
        have h1 := ih t ht (lt_trans ht hidx)
        have hlay_le : layerOf spec t ≤ s.castSucc := layerOf_mono_lt hdeg hts
        exact h1.weaken (by have : (layerOf spec t).val ≤ s.castSucc.val := hlay_le; omega)
          (Nat.mul_le_mul_right _ (hdeg.d_le_of_le hlay_le))
      have hsum_form : ∀ (n : ℕ) (hn : n ≤ spec.Ns s.castSucc) (coef : List ℕ),
          BasePolyForm (repeats m i) (2 * s.castSucc.val) (spec.d s.castSucc * M₀ m i)
            (fun l => ∑ t ∈ Finset.range n,
              if ht : t < idx then C ((coef.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0) := by
        intro n hn coef
        refine BasePolyForm.sum (Finset.range n) _ fun t ht => ?_
        by_cases hti : t < idx
        · simp only [hti, ↓reduceDIte]
          exact (hterm_form t hti (lt_of_lt_of_le (Finset.mem_range.mp ht) hn)).smul_real _
        · simp only [hti, ↓reduceDIte]
          exact BasePolyForm.zero _ _ _
      set dDiff := (spec.d s.succ - spec.d s.castSucc) * M₀ m i
      have hdeg_add : spec.d s.castSucc * M₀ m i + dDiff = spec.d s.succ * M₀ m i := by
        have hle : spec.d s.castSucc ≤ spec.d s.succ := by have := hdeg.d_double s; omega
        dsimp only [dDiff]; rw [← Nat.add_mul, Nat.add_sub_of_le hle]
      have h2s : 2 * s.castSucc.val + 1 + 1 = 2 * s.succ.val := by simp; omega
      have hcomp_deg : ∀ (cs : List ℕ), cs.length - 1 ≤ spec.d s.succ - spec.d s.castSucc →
          (compXpow (polyOfList (R := ℝ) cs) (J m i)).natDegree * repeats m i ≤ dDiff := by
        intro cs hcs
        calc (compXpow (polyOfList (R := ℝ) cs) (J m i)).natDegree * repeats m i
            ≤ ((polyOfList (R := ℝ) cs).natDegree * J m i) * repeats m i :=
              Nat.mul_le_mul_right _ (natDegree_compXpow_le _ _)
          _ = (polyOfList (R := ℝ) cs).natDegree * M₀ m i := by unfold M₀; ring
          _ ≤ (spec.d s.succ - spec.d s.castSucc) * M₀ m i :=
              Nat.mul_le_mul_right _ ((natDegree_polyOfList_le _).trans hcs)
      have hF1 : BasePolyForm (repeats m i) (2 * s.castSucc.val + 1) (spec.d s.castSucc * M₀ m i)
          (fun l => C (theta α β l.val) * (∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then C ((sg.a1.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0) +
            C (1 - theta α β l.val) * (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then C ((tg.b1.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0)) :=
        ((hsum_form sg.nPrev hgb.1 sg.a1).mul_theta α β).add
          ((hsum_form tg.nPrev hgb.2.1 tg.b1).mul_one_sub_theta α β)
      have hG1 : BasePolyForm (repeats m i) (2 * s.castSucc.val + 1) (spec.d s.castSucc * M₀ m i)
          (fun l => C (theta α β l.val) * (∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then C ((sg.a2.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0) +
            C (1 - theta α β l.val) * (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then C ((tg.b2.getD t 0 : ℕ) : ℝ) * baseVal (tmplReg m i spec α β t l inst) else 0)) :=
        ((hsum_form sg.nPrev hgb.1 sg.a2).mul_theta α β).add
          ((hsum_form tg.nPrev hgb.2.1 tg.b2).mul_one_sub_theta α β)
      have hP1 := hF1.mul_affine (dA := dDiff) α β _ _ (hcomp_deg _ hgb.2.2.1) (hcomp_deg _ hgb.2.2.2.2.1)
      have hP2 := hG1.mul_affine (dA := dDiff) α β _ _ (hcomp_deg _ hgb.2.2.2.1) (hcomp_deg _ hgb.2.2.2.2.2)
      rw [h2s, hdeg_add] at hP1 hP2
      exact hP1.add hP2

/-- Stage 1 data: `V₁ ≥ s0.V` containing all `tmplReg m i spec α β idx l inst` for `idx < spec.N`,
built in `(spec.N - spec.w 0) * M₀ m i` gates. -/
structure Stage1Data (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ)
    (s0 : Stage0Data m i spec) where
  V : Register (Param (ParamIdx m i spec))
  reach : Reachable (R m i) (MvPolynomial.X .eps) s0.V V ((spec.N - spec.w 0) * M₀ m i)
  reg_mem : ∀ (idx : ℕ), idx < spec.N → ∀ (l : Fin (repeats m i)) (inst : Fin (J m i)),
    tmplReg m i spec α β idx l inst ∈ V

theorem build_stage1 {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (α β : ℝ) (s0 : Stage0Data m i spec) :
    Nonempty (Stage1Data m i spec α β s0) := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hstep_ind : ∀ num ≤ spec.srcGates.size,
      ∃ V : Register (Param (ParamIdx m i spec)),
        Reachable (R m i) (MvPolynomial.X .eps) s0.V V (num * M₀ m i) ∧
        ∀ (idx : ℕ), idx < spec.w 0 + num → ∀ (l : Fin (repeats m i)) (inst : Fin (J m i)),
          tmplReg m i spec α β idx l inst ∈ V := by
    intro num hnum
    induction num with
    | zero =>
      refine ⟨s0.V, by simpa using Reachable.refl s0.V, fun idx hidx l inst => ?_⟩
      have hw0 : idx < spec.w 0 := by omega
      rw [tmplReg]; simp only [hw0, ↓reduceIte]
      have hle : l.val + inst.val * repeats m i + idx * M₀ m i ≤ A₀ m i := by
        have hinner : l.val + inst.val * repeats m i < M₀ m i := by
          unfold M₀
          have : (inst.val + 1) * repeats m i ≤ J m i * repeats m i :=
            Nat.mul_le_mul_right _ (by omega)
          have := l.isLt; nlinarith
        have houter : (idx + 1) * M₀ m i ≤ spec.w 0 * M₀ m i := Nat.mul_le_mul_right _ (by omega)
        have hA0 : spec.w 0 * M₀ m i = A₀ m i := by unfold A₀; rw [hdeg.w0_eq]
        nlinarith
      exact s0.A0_mem _ hle
    | succ k ih =>
      obtain ⟨Vk, hrk, hmemk⟩ := ih (by omega)
      have hk : k < spec.srcGates.size := by omega
      have hk' : k < spec.tgtGates.size := by rw [hwf.2.1]; exact hk
      set idx := spec.w 0 + k
      have hidxN : idx < spec.N := by have := hwf.1; omega
      obtain ⟨s, _, hlo, hhi⟩ := layerOf_spec hdeg (by omega) hidxN
      have hgb := hdeg.gate_bounds k hk hk' s hlo hhi
      have htg_eq : spec.tgtGates.getD k ⟨0, [], [], [], []⟩ = spec.tgtGates[k] := by
        simp [Array.getD, hk']
      have hsg_eq : spec.srcGates.getD k ⟨0, [], [], [], []⟩ = spec.srcGates[k] := by
        simp [Array.getD, hk]
      -- Build all M₀ = J * M copies for gate k in M₀ steps!
      have hpair_build : ∀ (pairs : List (Fin (repeats m i) × Fin (J m i))),
          ∃ Wp : Register (Param (ParamIdx m i spec)),
            Reachable (R m i) (MvPolynomial.X .eps) Vk Wp pairs.length ∧
            ∀ p ∈ pairs, tmplReg m i spec α β idx p.1 p.2 ∈ Wp := by
        intro pairs
        induction pairs with
        | nil => exact ⟨Vk, .refl Vk, fun _ hp => by simp at hp⟩
        | cons p ps ihp =>
          obtain ⟨Wp, hrp, hmemp⟩ := ihp
          set l := p.1
          set inst := p.2
          have hV_le : s0.V ≤ Wp := hrk.le.trans hrp.le
          have hVk_le : Vk ≤ Wp := hrp.le
          -- Show A, D, A*D ∈ Wp via Z0_mem
          have hA_degZ : (C (theta α β l.val) * polyOfList (R := ℝ) (spec.srcGates[k]).A1 +
              C (1 - theta α β l.val) * polyOfList (R := ℝ) (spec.tgtGates[k]).D1).natDegree ≤ 256 := by
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans
                (hgb.2.2.1.trans (hdeg.d_diff_le s)))
            · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans
                (hgb.2.2.2.2.1.trans (hdeg.d_diff_le s)))
          have hD_degZ : (C (theta α β l.val) * polyOfList (R := ℝ) (spec.srcGates[k]).A2 +
              C (1 - theta α β l.val) * polyOfList (R := ℝ) (spec.tgtGates[k]).D2).natDegree ≤ 256 := by
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans
                (hgb.2.2.2.1.trans (hdeg.d_diff_le s)))
            · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans
                (hgb.2.2.2.2.2.trans (hdeg.d_diff_le s)))
          have hA_comp : tmplA m i spec α β l.val k = compXpow
              (C (theta α β l.val) * polyOfList (R := ℝ) (spec.srcGates[k]).A1 +
               C (1 - theta α β l.val) * polyOfList (R := ℝ) (spec.tgtGates[k]).D1) (M₀ m i) := by
            unfold tmplA; rw [hsg_eq, htg_eq]
            simp [compXpow, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
          have hD_comp : tmplD m i spec α β l.val k = compXpow
              (C (theta α β l.val) * polyOfList (R := ℝ) (spec.srcGates[k]).A2 +
               C (1 - theta α β l.val) * polyOfList (R := ℝ) (spec.tgtGates[k]).D2) (M₀ m i) := by
            unfold tmplD; rw [hsg_eq, htg_eq]
            simp [compXpow, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
          have hA_mem : liftP (σ := ParamIdx m i spec) (tmplA m i spec α β l.val k) ∈ Wp := by
            rw [hA_comp]
            exact liftP_compXpow_mem (fun j hj => hV_le (s0.Z0_mem j hj)) (hA_degZ.trans (by omega))
          have hD_mem : liftP (σ := ParamIdx m i spec) (tmplD m i spec α β l.val k) ∈ Wp := by
            rw [hD_comp]
            exact liftP_compXpow_mem (fun j hj => hV_le (s0.Z0_mem j hj)) (hD_degZ.trans (by omega))
          have hAD_mem : liftP (σ := ParamIdx m i spec) (tmplA m i spec α β l.val k) *
              liftP (σ := ParamIdx m i spec) (tmplD m i spec α β l.val k) ∈ Wp := by
            rw [liftP, liftP, ← Polynomial.map_mul, hA_comp, hD_comp]
            have hmul_comp : ∀ (p q : ℝ[X]), compXpow p (M₀ m i) * compXpow q (M₀ m i) =
                compXpow (p * q) (M₀ m i) := fun p q => by simp [compXpow, Polynomial.mul_comp]
            rw [hmul_comp]
            exact liftP_compXpow_mem (fun j hj => hV_le (s0.Z0_mem j hj))
              (natDegree_mul_le.trans (by omega))
          -- Show F, G ∈ Wp and deg ≤ bCap 6
          have hsub_idx : idx - spec.w 0 = k := Nat.add_sub_cancel_left _ _
          have hnot_w0 : ¬ idx < spec.w 0 := by omega
          have hF_mem : ((∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0)) ∈ Wp := by
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
            · refine Submodule.sum_mem _ fun t _ => ?_
              split_ifs with hti
              · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hVk_le (hmemk t hti l inst))
              · exact Submodule.zero_mem _
            · refine Submodule.sum_mem _ fun t _ => ?_
              split_ifs with hti
              · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hVk_le (hmemk t hti l inst))
              · exact Submodule.zero_mem _
            · refine Submodule.sum_mem _ fun t _ => ?_
              rw [htg_eq]
              split_ifs with hti
              · refine Submodule.sum_mem _ fun l' _ => Submodule.sum_mem _ fun inst' _ =>
                  Submodule.smul_mem _ _ (hVk_le (hmemk t.val hti.2 l' inst'))
              · exact Submodule.zero_mem _
          have hG_mem : ((∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0)) ∈ Wp := by
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
            · refine Submodule.sum_mem _ fun t _ => ?_
              split_ifs with hti
              · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hVk_le (hmemk t hti l inst))
              · exact Submodule.zero_mem _
            · refine Submodule.sum_mem _ fun t _ => ?_
              split_ifs with hti
              · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hVk_le (hmemk t hti l inst))
              · exact Submodule.zero_mem _
            · refine Submodule.sum_mem _ fun t _ => ?_
              rw [htg_eq]
              split_ifs with hti
              · refine Submodule.sum_mem _ fun l' _ => Submodule.sum_mem _ fun inst' _ =>
                  Submodule.smul_mem _ _ (hVk_le (hmemk t.val hti.2 l' inst'))
              · exact Submodule.zero_mem _
          have hb6_le_cap : bCap m i 6 ≤ capacity m i := by
            have := bCap_mono m i (show 6 ≤ depth m by have := h.room.depth_lower; omega)
            simpa [bCap_depth] using this
          have hraw_cap : ∀ (F G : (Param (ParamIdx m i spec))[X]),
              F.natDegree ≤ bCap m i 6 → G.natDegree ≤ bCap m i 6 →
              ((liftP (tmplA m i spec α β l.val k) + (MvPolynomial.X ParamIdx.eps : Param (ParamIdx m i spec)) • G) *
               (liftP (tmplD m i spec α β l.val k) + (MvPolynomial.X ParamIdx.eps : Param (ParamIdx m i spec)) • F)).natDegree ≤ R m i := by
            intro F G hFd hGd
            have hA_b6 : (liftP (σ := ParamIdx m i spec) (tmplA m i spec α β l.val k)).natDegree ≤ bCap m i 6 := by
              rw [hA_comp]
              refine (natDegree_liftP_le _).trans ((natDegree_compXpow_le _ _).trans ?_)
              have hle : (C (theta α β l.val) * polyOfList (R := ℝ) (spec.srcGates[k]).A1 +
                  C (1 - theta α β l.val) * polyOfList (R := ℝ) (spec.tgtGates[k]).D1).natDegree ≤ spec.cap := by
                have h1 : spec.d s.succ - spec.d s.castSucc ≤ spec.cap :=
                  (Nat.sub_le _ _).trans ((hdeg.d_le_of_le (Fin.le_last _)).trans hdeg.d6_le)
                refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
                · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans (hgb.2.2.1.trans h1))
                · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans (hgb.2.2.2.2.1.trans h1))
              unfold bCap; rw [← hdeg.cap_eq]; simp only [Nat.sub_self, pow_zero, mul_one]
              exact Nat.mul_le_mul_right _ hle
            have hD_b6 : (liftP (σ := ParamIdx m i spec) (tmplD m i spec α β l.val k)).natDegree ≤ bCap m i 6 := by
              rw [hD_comp]
              refine (natDegree_liftP_le _).trans ((natDegree_compXpow_le _ _).trans ?_)
              have hle : (C (theta α β l.val) * polyOfList (R := ℝ) (spec.srcGates[k]).A2 +
                  C (1 - theta α β l.val) * polyOfList (R := ℝ) (spec.tgtGates[k]).D2).natDegree ≤ spec.cap := by
                have h1 : spec.d s.succ - spec.d s.castSucc ≤ spec.cap :=
                  (Nat.sub_le _ _).trans ((hdeg.d_le_of_le (Fin.le_last _)).trans hdeg.d6_le)
                refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
                · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans (hgb.2.2.2.1.trans h1))
                · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyOfList_le _).trans (hgb.2.2.2.2.2.trans h1))
              unfold bCap; rw [← hdeg.cap_eq]; simp only [Nat.sub_self, pow_zero, mul_one]
              exact Nat.mul_le_mul_right _ hle
            refine natDegree_raw_step_le _ _ _ _ _ hA_b6 hD_b6 hFd hGd ?_
            have := h.actual_cap2; omega
          have hF_b6 : ((∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0)).natDegree ≤ bCap m i 6 := by
            refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
            · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
              split_ifs with hti
              · exact (natDegree_C_mul_le _ _).trans (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β (lt_trans hti hidxN) l inst))
              · simp
            · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
              split_ifs with hti
              · exact (natDegree_C_mul_le _ _).trans (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β (lt_trans hti hidxN) l inst))
              · simp
            · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
              by_cases hti : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx
              · simp only [hti]
                refine natDegree_sum_le_of_forall_le _ _ fun l' _ =>
                  natDegree_sum_le_of_forall_le _ _ fun inst' _ =>
                    (natDegree_smul_le _ _).trans (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β t.isLt l' inst'))
              · rw [dite_eq_right (fun h => absurd h hti)]; simp
          have hG_b6 : ((∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
            (∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0)).natDegree ≤ bCap m i 6 := by
            refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
            · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
              split_ifs with hti
              · exact (natDegree_C_mul_le _ _).trans (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β (lt_trans hti hidxN) l inst))
              · simp
            · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
              split_ifs with hti
              · exact (natDegree_C_mul_le _ _).trans (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β (lt_trans hti hidxN) l inst))
              · simp
            · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
              by_cases hti : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx
              · simp only [hti]
                refine natDegree_sum_le_of_forall_le _ _ fun l' _ =>
                  natDegree_sum_le_of_forall_le _ _ fun inst' _ =>
                    (natDegree_smul_le _ _).trans (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β t.isLt l' inst'))
              · rw [dite_eq_right (fun h => absurd h hti)]; simp
          have hstep1 := Reachable.single_step hA_mem hD_mem hAD_mem hF_mem hG_mem (hraw_cap _ _ hF_b6 hG_b6)
          have hstep1' : Reachable (R m i) (MvPolynomial.X ParamIdx.eps) Wp
              (adjoin Wp (tmplReg m i spec α β idx l inst)) 1 := by
            convert hstep1 using 2
            rw [tmplReg]; simp only [hnot_w0, ↓reduceIte, hsub_idx, hk, ↓reduceDIte]
          refine ⟨adjoin Wp (tmplReg m i spec α β idx l inst),
            by rw [List.length_cons]; exact hrp.trans hstep1', fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact new_mem _ _
          · exact old_mem (hmemp q hq')
      let allPairs : List (Fin (repeats m i) × Fin (J m i)) :=
        (List.finRange (repeats m i)).flatMap fun l => (List.finRange (J m i)).map fun inst => (l, inst)
      have hall_len : allPairs.length = M₀ m i := by
        simp [allPairs, List.length_flatMap, List.map_const', List.sum_replicate, M₀, mul_comm]
      have hall_mem : ∀ l inst, (l, inst) ∈ allPairs := fun l inst => by
        simp [allPairs]
      obtain ⟨Wp, hrp, hmemp⟩ := hpair_build allPairs
      rw [hall_len] at hrp
      refine ⟨Wp, by rw [Nat.succ_mul]; exact hrk.trans hrp, fun j hj l inst => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact hmemp (l, inst) (hall_mem l inst)
      · exact hrp.le (hmemk j hlt l inst)
  obtain ⟨V1, hr1, hmem1⟩ := hstep_ind spec.srcGates.size le_rfl
  have hsz : spec.srcGates.size = spec.N - spec.w 0 := by have := hwf.1; omega
  have hN_eq : spec.w 0 + spec.srcGates.size = spec.N := hwf.1
  exact ⟨{
    V := V1
    reach := hsz ▸ hr1
    reg_mem := fun idx hidx => hmem1 idx (hN_eq.symm ▸ hidx)
  }⟩

/-! ## Section 6: Stage 2 — Long Layers `7..s₀` and Short Tail Layers `s₀+1..r` -/

/-- Diagonal basis polynomial `u_j = (X^M)^j * ∑_{l'<M} X^{l'}` in `(Param (ParamIdx m i spec))[X]`. -/
def diagBasis (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (j : ℕ) :
    (Param (ParamIdx m i spec))[X] :=
  ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ j *
    ∑ l' ∈ Finset.range (repeats m i), (X : (Param (ParamIdx m i spec))[X]) ^ l'

lemma natDegree_diagBasis_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (j : ℕ) :
    (diagBasis m i spec j).natDegree < (j + 1) * repeats m i := by
  unfold diagBasis
  have h1 : (((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ j).natDegree ≤ j * repeats m i := by
    rw [← pow_mul, mul_comm]; exact natDegree_X_pow_le _
  have h2 : (∑ l' ∈ Finset.range (repeats m i), (X : (Param (ParamIdx m i spec))[X]) ^ l').natDegree ≤
      repeats m i - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun l' hl' => ?_
    exact (natDegree_X_pow_le l').trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hl'))
  calc (((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ j *
        ∑ l' ∈ Finset.range (repeats m i), (X : (Param (ParamIdx m i spec))[X]) ^ l').natDegree
      ≤ j * repeats m i + (repeats m i - 1) := natDegree_mul_le.trans (Nat.add_le_add h1 h2)
    _ < (j + 1) * repeats m i := by
        have : (j + 1) * repeats m i = j * repeats m i + repeats m i := by ring
        omega

/-- Diagonal correction polynomial for piece `(c, step)` in copy `l`, with width `chunkPieceW m i c step`. -/
def diagPiecePoly (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i)) :
    (Param (ParamIdx m i spec))[X] :=
  ∑ j : Fin (W m i / repeats m i + 1),
    if j.val * repeats m i < chunkPieceW m i c.val step then
      (MvPolynomial.X (ParamIdx.diagPiece c step l j) : Param (ParamIdx m i spec)) • diagBasis m i spec j.val
    else 0

lemma diagPiecePoly_mem {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (s0 : Stage0Data m i spec) {V : Register (Param (ParamIdx m i spec))} (hV : s0.V ≤ V)
    (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i)) :
    diagPiecePoly m i spec c step l ∈ V := by
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (hV (s0.diag_mem j.val (Nat.lt_succ_iff.mp j.isLt)))
  · exact Submodule.zero_mem _

lemma baseVal_diagPiecePoly (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i)) :
    baseVal (diagPiecePoly m i spec c step l) = 0 := by
  unfold diagPiecePoly baseVal
  rw [Polynomial.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · exact baseVal_smul_X_eq_zero _ _
  · simp

lemma natDegree_diagPiecePoly_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i) (c : Fin (S m)) (step : Fin (tail m + 1)) (l : Fin (repeats m i))
    (hw : 0 < chunkPieceW m i c.val step) :
    (diagPiecePoly m i spec c step l).natDegree < chunkPieceW m i c.val step := by
  unfold diagPiecePoly
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := chunkPieceW m i c.val step - 1) fun j _ => ?_) (by omega)
  split_ifs with hj
  · have hdvd : repeats m i ∣ chunkPieceW m i c.val step := repeats_dvd_chunkPieceW m i c.val step
    obtain ⟨q, hq⟩ := hdvd
    have hlt : (j.val + 1) * repeats m i ≤ chunkPieceW m i c.val step := by
      rw [hq] at hj ⊢
      have : j.val < q := by nlinarith
      nlinarith
    exact (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt ((natDegree_diagBasis_lt hM j.val).trans_le hlt))
  · simp

/-- Fixed `A` and `D` polynomials for layer `s = 7 + k` (`k < depth m - 6`):
- Long layers (`7 + k ≤ depth m - tail m`, i.e., `k < depth m - 6 - tail m`):
  `A = θ_l * X^{n_s + c*M} + (1 - θ_l) * X^{e_s}`, `D = (1 - θ_l) * X^{n_{s+1}}`.
- Short tail layers (`7 + k > depth m - tail m`, i.e., `step = k - (depth m - 6 - tail m) < tail m`):
  `A = X^{γ_{s, c}}`, `D = θ_l * X^{n_s + c*M} + (1 - θ_l) * X^{n_{s+1}}`. -/
def layerA (m : ℕ) (i : Fin 8) (α β : ℝ) (k : ℕ) (c : Fin (S m)) (l : ℕ) : ℝ[X] :=
  if k < depth m - 6 - tail m then
    C (theta α β l) * X ^ (nAt m i (7 + k) + c.val * repeats m i) +
      C (1 - theta α β l) * X ^ (eAt m i (7 + k))
  else
    let step := k - (depth m - 6 - tail m)
    if hs : step < tail m then
      X ^ (jumpGamma m i c ⟨step, hs⟩)
    else 0

def layerD (m : ℕ) (i : Fin 8) (α β : ℝ) (k : ℕ) (c : Fin (S m)) (l : ℕ) : ℝ[X] :=
  if k < depth m - 6 - tail m then
    C (1 - theta α β l) * X ^ (nAt m i (7 + k + 1))
  else
    C (theta α β l) * X ^ (nAt m i (7 + k) + c.val * repeats m i) +
      C (1 - theta α β l) * X ^ (nAt m i (7 + k + 1))

/-- Uniform register lookup across layers `0 .. 6 + k`:
- `reg < n₇ m i`: template register `(idx, inst, l')` where `reg = (idx * J + inst) * M + l'`.
- `reg = n₇ m i + q * A m i + c' * M + l'` (`q < k`): layer `7 + q` register `chainReg (q + 1) c' l'`. -/
def chainReg (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ)
    (k : ℕ) (c : Fin (S m)) (l : Fin (repeats m i)) : (Param (ParamIdx m i spec))[X] :=
  match k with
  | 0 =>
    if hc : c.val < spec.u * J m i then
      have hJ : 0 < J m i := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hc
      tmplReg m i spec α β (spec.Ns ⟨5, by decide⟩ + c.val / J m i) l ⟨c.val % J m i, Nat.mod_lt _ hJ⟩
    else 0
  | k + 1 =>
    if hk : k < depth m - 6 then
      let prevReg (r : ℕ) : (Param (ParamIdx m i spec))[X] :=
        if hr : r < n₇ m i then
          if hM0 : 0 < M₀ m i then
            have hM : 0 < repeats m i := by
              unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0
            have hJ : 0 < J m i := by
              unfold M₀ at hM0; exact Nat.pos_of_mul_pos_right hM0
            tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ hM⟩
              ⟨(r % M₀ m i) / repeats m i, by
                have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          else 0
        else
          if hA : 0 < A m i then
            have hM : 0 < repeats m i := by
              unfold A at hA; exact Nat.pos_of_mul_pos_left hA
            have hS : 0 < S m := by
              unfold A at hA; exact Nat.pos_of_mul_pos_right hA
            let q := (r - n₇ m i) / A m i
            if hq : q < k then
              let rem := (r - n₇ m i) % A m i
              chainReg m i spec α β (q + 1)
                ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                  have : rem < S m * repeats m i := Nat.mod_lt _ hA
                  rwa [mul_comm])⟩
                ⟨rem % repeats m i, Nat.mod_lt _ hM⟩
            else 0
          else 0
      let f_lin : (Param (ParamIdx m i spec))[X] :=
        (if k = 0 then
          ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
            else 0) +
        (if hshort : depth m - 6 - tail m ≤ k then
          let step := k - (depth m - 6 - tail m)
          if hs : step < tail m + 1 then
            diagPiecePoly m i spec c ⟨step, hs⟩ l
          else 0
        else 0)
      let g_lin : (Param (ParamIdx m i spec))[X] :=
        ∑ reg : Fin (U m i),
          if reg.val < nAt m i (7 + k) then
            (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
          else 0
      let Yprev := chainReg m i spec α β k c l
      let F : (Param (ParamIdx m i spec))[X] :=
        if k < depth m - 6 - tail m then
          C (MvPolynomial.C (theta α β l.val)) * (X : (Param (ParamIdx m i spec))[X]) ^ l.val +
          C (MvPolynomial.C (1 - theta α β l.val)) * Yprev + f_lin
        else
          Yprev + f_lin
      let G : (Param (ParamIdx m i spec))[X] :=
        if k < depth m - 6 - tail m then
          g_lin
        else
          (X : (Param (ParamIdx m i spec))[X]) ^ l.val + g_lin
      corrected (MvPolynomial.X .eps)
        (liftP (layerA m i α β k c l.val))
        (liftP (layerD m i α β k c l.val))
        F G
    else 0
termination_by k

/-- Lookup any of the `U m i` registers produced by layers `0..depth m`. -/
def allReg (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ) (r : ℕ) :
    (Param (ParamIdx m i spec))[X] :=
  if r < n₇ m i then
    if hM0 : 0 < M₀ m i then
      have hM : 0 < repeats m i := by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0
      have hJ : 0 < J m i := by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_right hM0
      tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ hM⟩
        ⟨(r % M₀ m i) / repeats m i, by
          have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    else 0
  else
    if hA : 0 < A m i then
      have hM : 0 < repeats m i := by unfold A at hA; exact Nat.pos_of_mul_pos_left hA
      let q := (r - n₇ m i) / A m i
      let rem := (r - n₇ m i) % A m i
      chainReg m i spec α β (q + 1)
        ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
          have : rem < S m * repeats m i := Nat.mod_lt _ hA
          rwa [mul_comm])⟩
        ⟨rem % repeats m i, Nat.mod_lt _ hM⟩
    else 0

/-- Degree bound for `chainReg k c l`: for every `k ≤ depth m - 6`,
`(chainReg k c l).natDegree < bCap m i (6 + k)`. -/
lemma natDegree_chainReg_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β : ℝ) :
    ∀ k ≤ depth m - 6, ∀ (c : Fin (S m)) (l : Fin (repeats m i)),
      (chainReg m i spec α β k c l).natDegree < bCap m i (6 + k) := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hA_pos : 0 < A m i := Nat.mul_pos (by unfold S; positivity) hM_pos
  have hb6_pos : 0 < bCap m i 6 := by
    unfold bCap; simp only [Nat.sub_self, pow_zero, mul_one]
    have hcap : 0 < (table i).cap := by fin_cases i <;> decide
    exact Nat.mul_pos hcap hM0_pos
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c l
    cases k with
    | zero =>
      simp only [Nat.add_zero, chainReg]
      split_ifs with hc
      · have hJ : 0 < J m i := Nat.pos_of_mul_pos_right hM0_pos
        have hdiv : c.val / J m i < spec.u := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        exact natDegree_tmplReg_lt_bCap6 h hwf hdeg α β (hwf.2.2.2.2 _ hdiv) l _
      · simp [hb6_pos]
    | succ k' =>
      have hk' : k' < depth m - 6 := by omega
      have hbprev_pos : 0 < bCap m i (6 + k') :=
        lt_of_lt_of_le hb6_pos (bCap_mono m i (by omega))
      have hb_double : bCap m i (6 + (k' + 1)) = 2 * bCap m i (6 + k') := by
        have : 6 + (k' + 1) = (6 + k') + 1 := by omega
        rw [this]; exact bCap_succ_eq_two_mul m i (by omega)
      -- Bound every previous register r < nAt (7 + k') by < bCap (6 + k')
      have hprev_deg : ∀ r < nAt m i (7 + k'),
          (if hr : r < n₇ m i then
            if hM0 : 0 < M₀ m i then
              tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                ⟨(r % M₀ m i) / repeats m i, by
                  have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            else 0
          else
            if hA : 0 < A m i then
              if hq : (r - n₇ m i) / A m i < k' then
                chainReg m i spec α β ((r - n₇ m i) / A m i + 1)
                  ⟨((r - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                    have : (r - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                    rwa [mul_comm])⟩
                  ⟨((r - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
              else 0
            else 0).natDegree < bCap m i (6 + k') := by
        intro r hr
        by_cases hr7 : r < n₇ m i
        · simp only [hr7, ↓reduceDIte, hM0_pos]
          have hdiv : r / M₀ m i < spec.N := by
            rw [hN]; exact Nat.div_lt_of_lt_mul (by unfold n₇ at hr7; rwa [mul_comm])
          exact lt_of_lt_of_le (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β hdiv _ _)
            (bCap_mono m i (by omega))
        · simp only [hr7, ↓reduceDIte, hA_pos]
          split_ifs with hq
          · have h1 := ih ((r - n₇ m i) / A m i + 1) (by omega) (by omega)
            exact lt_of_lt_of_le (h1 _ _) (bCap_mono m i (by omega))
          · simp [hbprev_pos]
      -- Bound layerA and layerD by ≤ bCap (6 + k')
      have he_le : eAt m i (7 + k') ≤ bCap m i (6 + k') := by
        have := eAt_le_bCap h (7 + k') (by omega)
        simpa [show 7 + k' - 1 = 6 + k' by omega] using this
      have hn_le : nAt m i (7 + k' + 1) ≤ bCap m i (6 + k') :=
        (nAt_succ_le_eAt m i (by omega)).trans he_le
      have hnc_le : nAt m i (7 + k') + c.val * repeats m i ≤ bCap m i (6 + k') := by
        have h1 : c.val * repeats m i ≤ A m i := by
          unfold A; exact Nat.mul_le_mul_right _ (le_of_lt c.isLt)
        have h2 : nAt m i (7 + k') + A m i = nAt m i (7 + k' + 1) := (nAt_succ m i (by omega)).symm
        omega
      have hA_deg : (liftP (σ := ParamIdx m i spec) (layerA m i α β k' c l.val)).natDegree ≤ bCap m i (6 + k') := by
        refine (natDegree_liftP_le _).trans ?_
        unfold layerA
        split_ifs with hlong
        · exact (natDegree_add_le _ _).trans (max_le
            ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hnc_le))
            ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans he_le)))
        · dsimp only; split_ifs with hs
          · refine (natDegree_X_pow_le _).trans ?_
            have hj := h.jump_le c ⟨k' - (depth m - 6 - tail m), hs⟩
            have hdl := h.room.depth_lower
            have heq : depth m - tail m + (k' - (depth m - 6 - tail m)) = 6 + k' := by omega
            rwa [heq] at hj
          · simp
      have hD_deg : (liftP (σ := ParamIdx m i spec) (layerD m i α β k' c l.val)).natDegree ≤ bCap m i (6 + k') := by
        refine (natDegree_liftP_le _).trans ?_
        unfold layerD
        split_ifs with hlong
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hn_le)
        · exact (natDegree_add_le _ _).trans (max_le
            ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hnc_le))
            ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hn_le)))
      -- Bound f_lin, g_lin, Yprev, X^l by < bCap (6 + k')
      have hXl_lt : ((X : (Param (ParamIdx m i spec))[X]) ^ l.val).natDegree < bCap m i (6 + k') := by
        have hl_lt : l.val < bCap m i 6 := by
          have h1 : l.val < repeats m i := l.isLt
          have h2 : repeats m i ≤ M₀ m i := by
            unfold M₀; simpa using Nat.mul_le_mul_right (repeats m i) (Nat.pos_of_mul_pos_right hM0_pos)
          have h3 : M₀ m i ≤ bCap m i 6 := by
            unfold bCap; simp only [Nat.sub_self, pow_zero, mul_one]
            have hcap : 1 ≤ (table i).cap := by fin_cases i <;> decide
            simpa using Nat.mul_le_mul_right (M₀ m i) hcap
          omega
        exact (natDegree_X_pow_le _).trans_lt (lt_of_lt_of_le hl_lt (bCap_mono m i (by omega)))
      have hYprev_lt : (chainReg m i spec α β k' c l).natDegree < bCap m i (6 + k') :=
        ih k' (by omega) (by omega) c l
      have hdiag_le : ∀ (hshort : depth m - 6 - tail m ≤ k') (hs : k' - (depth m - 6 - tail m) < tail m + 1),
          (diagPiecePoly m i spec c ⟨k' - (depth m - 6 - tail m), hs⟩ l).natDegree ≤ bCap m i (6 + k') - 1 := by
        intro hshort hs
        set step : Fin (tail m + 1) := ⟨k' - (depth m - 6 - tail m), hs⟩
        have hw_le : chunkPieceW m i c.val step ≤ bCap m i (6 + k') := by
          by_cases h0 : step.val = 0
          · have hst0 : step = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
            rw [hst0]
            have hdl := h.room.depth_lower
            have h1 := longWidth_le_bCap_s0 h c.val
            have h2 : depth m - tail m = 6 + k' := by dsimp only [step] at h0; omega
            rwa [h2] at h1
          · have hstep_pred : step.val - 1 < tail m := by omega
            have hst_eq : step = (⟨step.val - 1, hstep_pred⟩ : Fin (tail m)).succ :=
              Fin.ext (by simp; omega)
            rw [hst_eq]
            have h1 := h.jump_ge c ⟨step.val - 1, hstep_pred⟩
            have h2 := h.jump_le c ⟨step.val - 1, hstep_pred⟩
            have hdl := h.room.depth_lower
            have h3 : depth m - tail m + (step.val - 1) ≤ 6 + k' := by dsimp only [step]; omega
            exact (h1.trans h2).trans (bCap_mono m i h3)
        by_cases hw0 : chunkPieceW m i c.val step = 0
        · have hzero : diagPiecePoly m i spec c step l = 0 := by
            unfold diagPiecePoly; refine Finset.sum_eq_zero fun j _ => by simp [hw0]
          rw [hzero]; simp
        · exact Nat.le_sub_one_of_lt ((natDegree_diagPiecePoly_lt hM_pos c step l (by omega)).trans_le hw_le)
      -- Now unfold chainReg (k' + 1)
      rw [chainReg]; simp only [hk', ↓reduceDIte]
      have hF_le : (if k' < depth m - 6 - tail m then
          C (MvPolynomial.C (theta α β l.val)) * (X : (Param (ParamIdx m i spec))[X]) ^ l.val +
          C (MvPolynomial.C (1 - theta α β l.val)) * chainReg m i spec α β k' c l +
          ((if k' = 0 then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
                (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else
              ∑ reg : Fin (U m i),
                if reg.val < nAt m i (7 + k') then
                  (MvPolynomial.X (ParamIdx.layerF ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) •
                    (if hr : reg.val < n₇ m i then
                      if hM0 : 0 < M₀ m i then
                        tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                          ⟨(reg.val % M₀ m i) / repeats m i, by
                            have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                      else 0
                    else
                      if hA : 0 < A m i then
                        if hq : (reg.val - n₇ m i) / A m i < k' then
                          chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                            ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                              have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                              rwa [mul_comm])⟩
                            ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                        else 0
                      else 0)
                else 0) +
            if hshort : depth m - 6 - tail m ≤ k' then
              if hs : k' - (depth m - 6 - tail m) < tail m + 1 then
                diagPiecePoly m i spec c ⟨k' - (depth m - 6 - tail m), hs⟩ l
              else 0
            else 0)
        else
          chainReg m i spec α β k' c l +
          ((if k' = 0 then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
                (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else
              ∑ reg : Fin (U m i),
                if reg.val < nAt m i (7 + k') then
                  (MvPolynomial.X (ParamIdx.layerF ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) •
                    (if hr : reg.val < n₇ m i then
                      if hM0 : 0 < M₀ m i then
                        tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                          ⟨(reg.val % M₀ m i) / repeats m i, by
                            have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                      else 0
                    else
                      if hA : 0 < A m i then
                        if hq : (reg.val - n₇ m i) / A m i < k' then
                          chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                            ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                              have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                              rwa [mul_comm])⟩
                            ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                        else 0
                      else 0)
                else 0) +
            if hshort : depth m - 6 - tail m ≤ k' then
              if hs : k' - (depth m - 6 - tail m) < tail m + 1 then
                diagPiecePoly m i spec c ⟨k' - (depth m - 6 - tail m), hs⟩ l
              else 0
            else 0)).natDegree ≤ bCap m i (6 + k') - 1 := by
        have hflin_le : ((if k' = 0 then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
                (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else
              ∑ reg : Fin (U m i),
                if reg.val < nAt m i (7 + k') then
                  (MvPolynomial.X (ParamIdx.layerF ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) •
                    (if hr : reg.val < n₇ m i then
                      if hM0 : 0 < M₀ m i then
                        tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                          ⟨(reg.val % M₀ m i) / repeats m i, by
                            have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                      else 0
                    else
                      if hA : 0 < A m i then
                        if hq : (reg.val - n₇ m i) / A m i < k' then
                          chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                            ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                              have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                              rwa [mul_comm])⟩
                            ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                        else 0
                      else 0)
                else 0) +
            if hshort : depth m - 6 - tail m ≤ k' then
              if hs : k' - (depth m - 6 - tail m) < tail m + 1 then
                diagPiecePoly m i spec c ⟨k' - (depth m - 6 - tail m), hs⟩ l
              else 0
            else 0).natDegree ≤ bCap m i (6 + k') - 1 := by
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · split_ifs with hk0
            · refine natDegree_sum_le_of_forall_le _ _ fun l' _ =>
                natDegree_sum_le_of_forall_le _ _ fun inst' _ =>
                  natDegree_sum_le_of_forall_le _ _ fun t _ =>
                    (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt
                      (lt_of_lt_of_le (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β t.isLt l' inst')
                        (bCap_mono m i (by omega))))
            · refine natDegree_sum_le_of_forall_le _ _ fun reg _ => ?_
              by_cases hreg : reg.val < nAt m i (7 + k')
              · simp only [hreg, ↓reduceIte]
                have hd := hprev_deg reg.val hreg
                simp only [hM0_pos, hA_pos, ↓reduceDIte] at hd
                exact (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt hd)
              · simp only [hreg, ↓reduceIte, natDegree_zero, Nat.zero_le]
          · by_cases hshort : depth m - 6 - tail m ≤ k'
            · simp only [hshort, ↓reduceDIte]
              by_cases hs : k' - (depth m - 6 - tail m) < tail m + 1
              · simp only [hs, ↓reduceDIte]; exact hdiag_le hshort hs
              · simp only [hs, ↓reduceDIte, natDegree_zero, Nat.zero_le]
            · simp only [hshort, ↓reduceDIte, natDegree_zero, Nat.zero_le]
        by_cases hlong : k' < depth m - 6 - tail m
        · simp only [hlong, ↓reduceIte]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) hflin_le)
          · exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt hXl_lt)
          · exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt hYprev_lt)
        · simp only [hlong, ↓reduceIte]
          exact (natDegree_add_le _ _).trans (max_le (Nat.le_sub_one_of_lt hYprev_lt) hflin_le)
      have hG_le : (if k' < depth m - 6 - tail m then
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k') then
              (MvPolynomial.X (ParamIdx.layerG ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    if hq : (reg.val - n₇ m i) / A m i < k' then
                      chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                        ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0
        else
          (X : (Param (ParamIdx m i spec))[X]) ^ l.val +
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k') then
              (MvPolynomial.X (ParamIdx.layerG ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    if hq : (reg.val - n₇ m i) / A m i < k' then
                      chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                        ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0).natDegree ≤ bCap m i (6 + k') - 1 := by
        have hglin : (∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k') then
              (MvPolynomial.X (ParamIdx.layerG ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i) ⟨reg.val % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, by
                        have : reg.val % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                  else 0
                else
                  if hA : 0 < A m i then
                    if hq : (reg.val - n₇ m i) / A m i < k' then
                      chainReg m i spec α β ((reg.val - n₇ m i) / A m i + 1)
                        ⟨((reg.val - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                          have : (reg.val - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                          rwa [mul_comm])⟩
                        ⟨((reg.val - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                    else 0
                  else 0)
            else 0).natDegree ≤ bCap m i (6 + k') - 1 := by
          refine natDegree_sum_le_of_forall_le _ _ fun reg _ => ?_
          by_cases hreg : reg.val < nAt m i (7 + k')
          · simp only [hreg, ↓reduceIte]
            exact (natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (hprev_deg reg.val hreg))
          · simp only [hreg, ↓reduceIte, natDegree_zero, Nat.zero_le]
        by_cases hlong : k' < depth m - 6 - tail m
        · simp only [hlong, ↓reduceIte]; exact hglin
        · simp only [hlong, ↓reduceIte]
          exact (natDegree_add_le _ _).trans (max_le (Nat.le_sub_one_of_lt hXl_lt) hglin)
      have hcorr := natDegree_corrected_le (d := 2 * bCap m i (6 + k') - 1) (MvPolynomial.X .eps) _ _ _ _
        (natDegree_mul_le.trans ((Nat.add_le_add hA_deg hF_le).trans (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add hD_deg hG_le).trans (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add hF_le hG_le).trans (by omega)))
      rw [hb_double]; omega

/-- `baseVal` of long layers `0 .. depth m - 6 - tail m`:
satisfies `BasePolyForm (repeats m i) (12 + 2 * k) (chunkPieceW m i c 0)` (in fact `< W m i`!). -/
lemma baseVal_chainReg_long_form {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (α β : ℝ) (c : Fin (S m)) :
    ∀ k ≤ depth m - 6 - tail m,
      BasePolyForm (repeats m i) (12 + 2 * k)
        (bCap m i 6 + ∑ z ∈ Finset.range k, eAt m i (7 + z))
        (fun l => baseVal (chainReg m i spec α β k c l)) := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hb6_pos : 0 < bCap m i 6 := by
    unfold bCap; simp only [Nat.sub_self, pow_zero, mul_one]
    have hcap : 0 < (table i).cap := by fin_cases i <;> decide
    exact Nat.mul_pos hcap hM0_pos
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Finset.range_zero, Finset.sum_empty]
    by_cases hc : c.val < spec.u * J m i
    · have hJ : 0 < J m i := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hc
      have hdiv : c.val / J m i < spec.u := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have h1 := baseVal_tmplReg_form h hwf hdeg α β (spec.Ns ⟨5, by decide⟩ + c.val / J m i)
        (hwf.2.2.2.2 _ hdiv) ⟨c.val % J m i, Nat.mod_lt _ hJ⟩
      have h2 : 2 * (layerOf spec (spec.Ns ⟨5, by decide⟩ + c.val / J m i)).val ≤ 12 := by
        have := (layerOf spec (spec.Ns ⟨5, by decide⟩ + c.val / J m i)).isLt; omega
      have h3 : spec.d (layerOf spec (spec.Ns ⟨5, by decide⟩ + c.val / J m i)) * M₀ m i ≤ bCap m i 6 := by
        have hd : spec.d (layerOf spec (spec.Ns ⟨5, by decide⟩ + c.val / J m i)) ≤ spec.cap :=
          (hdeg.d_le_of_le (Fin.le_last _)).trans hdeg.d6_le
        have hcap : spec.cap * M₀ m i = bCap m i 6 := by unfold bCap; rw [hdeg.cap_eq]; simp
        rw [← hcap]; exact Nat.mul_le_mul_right _ hd
      have heq : (fun l : Fin (repeats m i) => baseVal (chainReg m i spec α β 0 c l)) =
          (fun l => baseVal (tmplReg m i spec α β (spec.Ns ⟨5, by decide⟩ + c.val / J m i) l ⟨c.val % J m i, Nat.mod_lt _ hJ⟩)) := by
        funext l; simp [chainReg, hc]
      rw [heq]; exact h1.weaken h2 h3
    · have heq : (fun l : Fin (repeats m i) => baseVal (chainReg m i spec α β 0 c l)) = fun _ => 0 := by
        funext l; simp [chainReg, hc, baseVal]
      rw [heq]; exact BasePolyForm.zero _ _ _
  | succ k' ih =>
    have hlong : k' < depth m - 6 - tail m := by omega
    have hk' : k' < depth m - 6 := by omega
    have hprev := ih (by omega)
    have hbase_eq : (fun l : Fin (repeats m i) => baseVal (chainReg m i spec α β (k' + 1) c l)) =
        fun l =>
          (C (theta α β l.val) * compXpow (X ^ ((nAt m i (7 + k') + c.val * repeats m i) / repeats m i)) (repeats m i) +
           C (1 - theta α β l.val) * compXpow (X ^ (eAt m i (7 + k') / repeats m i)) (repeats m i)) *
          (C (theta α β l.val) * X ^ l.val + C (1 - theta α β l.val) * baseVal (chainReg m i spec α β k' c l)) := by
      funext l
      rw [chainReg]; simp only [hk', ↓reduceDIte, baseVal_corrected, baseVal_map_C, hlong, ↓reduceIte,
        show ¬ (depth m - 6 - tail m ≤ k') by omega, add_zero]
      -- g_lin and f_lin have baseVal = 0!
      have hg0 : ∀ (P : Fin (U m i) → (Param (ParamIdx m i spec))[X]),
          baseVal (∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k') then
              (MvPolynomial.X (ParamIdx.layerG ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) • P reg
            else 0) = 0 := by
        intro P
        unfold baseVal; rw [Polynomial.map_sum]
        refine Finset.sum_eq_zero fun reg _ => ?_
        by_cases hreg : reg.val < nAt m i (7 + k')
        · simp only [hreg, ↓reduceIte]; exact baseVal_smul_X_eq_zero _ _
        · simp only [hreg, ↓reduceIte, Polynomial.map_zero]
      have hf0 : ∀ (P : Fin (U m i) → (Param (ParamIdx m i spec))[X]),
          baseVal (if k' = 0 then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
              (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else
            ∑ reg : Fin (U m i),
              if reg.val < nAt m i (7 + k') then
                (MvPolynomial.X (ParamIdx.layerF ⟨k', hk'⟩ c l reg) : Param (ParamIdx m i spec)) • P reg
              else 0) = 0 := by
        intro P
        split_ifs
        · unfold baseVal; rw [Polynomial.map_sum]
          refine Finset.sum_eq_zero fun l' _ => ?_
          rw [Polynomial.map_sum]; refine Finset.sum_eq_zero fun inst' _ => ?_
          rw [Polynomial.map_sum]; refine Finset.sum_eq_zero fun t _ => baseVal_smul_X_eq_zero _ _
        · unfold baseVal; rw [Polynomial.map_sum]
          refine Finset.sum_eq_zero fun reg _ => ?_
          by_cases hreg : reg.val < nAt m i (7 + k')
          · simp only [hreg, ↓reduceIte]; exact baseVal_smul_X_eq_zero _ _
          · simp only [hreg, ↓reduceIte, Polynomial.map_zero]
      rw [baseVal_add, baseVal_add, hf0, hg0, add_zero, mul_zero, add_zero]
      have hA_eq : layerA m i α β k' c l.val =
          C (theta α β l.val) * compXpow (X ^ ((nAt m i (7 + k') + c.val * repeats m i) / repeats m i)) (repeats m i) +
          C (1 - theta α β l.val) * compXpow (X ^ (eAt m i (7 + k') / repeats m i)) (repeats m i) := by
        unfold layerA; simp only [hlong, ↓reduceIte, compXpow, Polynomial.X_pow_comp, ← pow_mul]
        have hd1 : repeats m i ∣ nAt m i (7 + k') + c.val * repeats m i :=
          dvd_add (repeats_dvd_nAt m i _) (dvd_mul_left _ _)
        have hd2 : repeats m i ∣ eAt m i (7 + k') := repeats_dvd_eAt m i _
        rw [mul_comm (repeats m i), Nat.div_mul_cancel hd1, mul_comm (repeats m i), Nat.div_mul_cancel hd2]
      rw [hA_eq]; congr 1
      simp [baseVal]
    rw [hbase_eq]
    have hXl : BasePolyForm (repeats m i) (12 + 2 * k')
        (bCap m i 6 + ∑ z ∈ Finset.range k', eAt m i (7 + z)) (fun l : Fin (repeats m i) => X ^ l.val) := by
      have := BasePolyForm.monomial (M := repeats m i) (D := 12 + 2 * k')
        (B := bCap m i 6 + ∑ z ∈ Finset.range k', eAt m i (7 + z)) (e := 0) (dvd_zero _) (by omega)
      simpa using this
    have hinner := (hXl.mul_theta α β).add (hprev.mul_one_sub_theta α β)
    have hdeg1 : ((X : ℝ[X]) ^ ((nAt m i (7 + k') + c.val * repeats m i) / repeats m i)).natDegree * repeats m i ≤
        eAt m i (7 + k') := by
      have h1 : nAt m i (7 + k') + c.val * repeats m i ≤ eAt m i (7 + k') := by
        have hcA : c.val * repeats m i ≤ A m i := by unfold A; exact Nat.mul_le_mul_right _ (le_of_lt c.isLt)
        have hsucc := nAt_succ m i (s := 7 + k') (by omega)
        have he := nAt_succ_le_eAt m i (s := 7 + k') (by omega)
        omega
      calc ((X : ℝ[X]) ^ ((nAt m i (7 + k') + c.val * repeats m i) / repeats m i)).natDegree * repeats m i
          ≤ ((nAt m i (7 + k') + c.val * repeats m i) / repeats m i) * repeats m i :=
            Nat.mul_le_mul_right _ (natDegree_X_pow_le _)
        _ ≤ nAt m i (7 + k') + c.val * repeats m i := Nat.div_mul_le_self _ _
        _ ≤ eAt m i (7 + k') := h1
    have hdeg2 : ((X : ℝ[X]) ^ (eAt m i (7 + k') / repeats m i)).natDegree * repeats m i ≤ eAt m i (7 + k') := by
      calc ((X : ℝ[X]) ^ (eAt m i (7 + k') / repeats m i)).natDegree * repeats m i
          ≤ (eAt m i (7 + k') / repeats m i) * repeats m i :=
            Nat.mul_le_mul_right _ (natDegree_X_pow_le _)
        _ ≤ eAt m i (7 + k') := Nat.div_mul_le_self _ _
    have hres := hinner.mul_affine (dA := eAt m i (7 + k')) α β _ _ hdeg1 hdeg2
    rw [show 12 + 2 * k' + 1 + 1 = 12 + 2 * (k' + 1) by omega,
        show bCap m i 6 + (∑ z ∈ Finset.range k', eAt m i (7 + z)) + eAt m i (7 + k') =
          bCap m i 6 + ∑ z ∈ Finset.range (k' + 1), eAt m i (7 + z) by
            rw [Finset.sum_range_succ, Nat.add_assoc]] at hres
    exact hres

/-- Stage 2 data: `V₂ ≥ s1.V` containing all `chainReg m i spec α β k c l` for `k ≤ depth m - 6`,
built in `(depth m - 6) * A m i` main gates plus fixed-monomial overhead. -/
structure Stage2Data (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (α β : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0) where
  V : Register (Param (ParamIdx m i spec))
  overhead : ℕ
  reach : Reachable (R m i) (MvPolynomial.X .eps) s1.V V ((depth m - 6) * A m i + overhead)
  overhead_le : overhead ≤
    (depth m - 6) * (5 * (2 * depth m + 65) + 2 * S m) +
    tail m * S m * (2 * depth m + 67)
  chain_mem : ∀ k ≤ depth m - 6, ∀ (c : Fin (S m)) (l : Fin (repeats m i)),
    chainReg m i spec α β k c l ∈ V

/-- Build `Stage2Data` from `Stage1Data`. -/
theorem build_stage2 {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (h : Setup m i) (hwf : specWellFormed spec) (hdeg : TemplateDegOK i spec)
    (hN : spec.N = N i) (hu : spec.u = u i) (α β : ℝ)
    (s0 : Stage0Data m i spec) (s1 : Stage1Data m i spec α β s0) :
    Nonempty (Stage2Data m i spec α β s0 s1) := by
  have hM_pos : 0 < repeats m i := h.room.starting.1
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hA_pos : 0 < A m i := Nat.mul_pos (by unfold S; positivity) hM_pos
  have hdl := h.room.depth_lower
  have hS_le_WM : S m ≤ W m i / repeats m i := by
    apply Nat.le_div_iff_mul_le hM_pos |>.mpr
    have h1 : S m * repeats m i = A m i := rfl
    rw [h1]; unfold W
    have h2 : A m i ≤ n₇ m i := h.A_le_n7
    omega
  -- Induct on num ≤ depth m - 6
  have hind : ∀ num ≤ depth m - 6,
      ∃ (V : Register (Param (ParamIdx m i spec))) (ov : ℕ),
        ov ≤ num * (5 * (2 * depth m + 65) + 2 * S m) +
          (num - (depth m - 6 - tail m)) * S m * (2 * depth m + 67) ∧
        Reachable (R m i) (MvPolynomial.X .eps) s1.V V (num * A m i + ov) ∧
        ∀ k ≤ num, ∀ (c : Fin (S m)) (l : Fin (repeats m i)),
          chainReg m i spec α β k c l ∈ V := by
    intro num hnum
    induction num with
    | zero =>
      refine ⟨s1.V, 0, by simp, by simpa using Reachable.refl s1.V, fun k hk c l => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [chainReg]
      split_ifs with hc
      · have hJ : 0 < J m i := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hc
        have hdiv : c.val / J m i < spec.u := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        exact s1.reg_mem _ (hwf.2.2.2.2 _ hdiv) l _
      · exact Submodule.zero_mem _
    | succ k ih =>
      obtain ⟨Vk, ovk, hovk, hrk, hmemk⟩ := ih (by omega)
      have hk : k < depth m - 6 := by omega
      have hVk_s0 : s0.V ≤ Vk := s1.reach.le.trans hrk.le
      -- Bounds on n_s, e_s, n_{s+1} ≤ bCap (6 + k) ≤ capacity m i
      have hb_le_cap : bCap m i (6 + k) ≤ capacity m i := by
        have := bCap_mono m i (show 6 + k ≤ depth m by omega)
        simpa [bCap_depth] using this
      have he_le : eAt m i (7 + k) ≤ bCap m i (6 + k) := by
        have := eAt_le_bCap h (7 + k) (by omega)
        simpa [show 7 + k - 1 = 6 + k by omega] using this
      have hn1_le : nAt m i (7 + k + 1) ≤ bCap m i (6 + k) :=
        (nAt_succ_le_eAt m i (by omega)).trans he_le
      have hn0_le : nAt m i (7 + k) ≤ bCap m i (6 + k) := by
        have := nAt_succ m i (s := 7 + k) (by omega); omega
      have hcap2R : 2 * bCap m i (6 + k) ≤ R m i := by have := h.actual_cap2; omega
      -- Step A: build the 5 base monomials for layer 7 + k:
      -- X^{n_s}, X^{e_s}, X^{n_{s+1}}, X^{n_s + n_{s+1}}, X^{e_s + n_{s+1}}
      obtain ⟨W1, m1, hm1, hr1, hXn0⟩ := reachable_monomial_from_stage0 h s0 hVk_s0
        (nAt m i (7 + k)) (by omega)
      obtain ⟨W2, m2, hm2, hr2, hXe⟩ := reachable_monomial_from_stage0 h s0 (hVk_s0.trans hr1.le)
        (eAt m i (7 + k)) (by omega)
      obtain ⟨W3, m3, hm3, hr3, hXn1⟩ := reachable_monomial_from_stage0 h s0
        (hVk_s0.trans (hr1.trans hr2).le) (nAt m i (7 + k + 1)) (by omega)
      obtain ⟨W4, m4, hm4, hr4, hXn01⟩ := reachable_monomial_from_stage0 h s0
        (hVk_s0.trans ((hr1.trans hr2).trans hr3).le) (nAt m i (7 + k) + nAt m i (7 + k + 1)) (by omega)
      obtain ⟨W5, m5, hm5, hr5, hXen1⟩ := reachable_monomial_from_stage0 h s0
        (hVk_s0.trans (((hr1.trans hr2).trans hr3).trans hr4).le)
        (eAt m i (7 + k) + nAt m i (7 + k + 1)) (by omega)
      have hr_base := (((hr1.trans hr2).trans hr3).trans hr4).trans hr5
      have hW5_s0 : s0.V ≤ W5 := hVk_s0.trans hr_base.le
      -- Step B: for each c < S m, build X^{n_s + c*M} and X^{n_s + n_{s+1} + c*M} (2*S m gates)
      have hbuild_c : ∀ t ≤ S m,
          ∃ Wc : Register (Param (ParamIdx m i spec)),
            Reachable (R m i) (MvPolynomial.X .eps) W5 Wc (2 * t) ∧
            ∀ c < t,
              ((X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + c * repeats m i)) ∈ Wc ∧
              ((X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + c * repeats m i + nAt m i (7 + k + 1))) ∈ Wc := by
        intro t ht
        induction t with
        | zero => exact ⟨W5, by simpa using Reachable.refl W5, fun c hc => by omega⟩
        | succ t' iht =>
          obtain ⟨Wc, hrc, hmemc⟩ := iht (by omega)
          have hZM_mem : ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t' ∈ Wc :=
            hrc.le (hW5_s0 (s0.ZM_mem t' (by omega)))
          have hXn0_W : (X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k) ∈ Wc :=
            hrc.le (hr5.le (hr4.le (hr3.le (hr2.le hXn0))))
          have hXn01_W : (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + nAt m i (7 + k + 1)) ∈ Wc :=
            hrc.le (hr5.le hXn01)
          have htM_le : t' * repeats m i ≤ A m i := by
            unfold A; exact Nat.mul_le_mul_right _ (by omega)
          have hnc_le : nAt m i (7 + k) + t' * repeats m i ≤ bCap m i (6 + k) := by
            have := nAt_succ m i (s := 7 + k) (by omega); omega
          have hmul1 : (X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k) *
              ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t' =
              X ^ (nAt m i (7 + k) + t' * repeats m i) := by
            rw [← pow_mul, ← pow_add, mul_comm (repeats m i) t']
          have hcap1 : ((X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k) *
              ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t').natDegree ≤ R m i := by
            rw [hmul1]; exact (natDegree_X_pow_le _).trans (by omega)
          set Wc1 := adjoin Wc ((X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k) *
              ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t')
          have hmul2 : (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + nAt m i (7 + k + 1)) *
              ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t' =
              X ^ (nAt m i (7 + k) + t' * repeats m i + nAt m i (7 + k + 1)) := by
            rw [← pow_mul, ← pow_add, mul_comm (repeats m i) t', Nat.add_right_comm]
          have hcap2 : ((X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + nAt m i (7 + k + 1)) *
              ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t').natDegree ≤ R m i := by
            rw [hmul2]; exact (natDegree_X_pow_le _).trans (by omega)
          set Wc2 := adjoin Wc1 ((X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + nAt m i (7 + k + 1)) *
              ((X : (Param (ParamIdx m i spec))[X]) ^ repeats m i) ^ t')
          have hrstep : Reachable (R m i) (MvPolynomial.X .eps) W5 Wc2 (2 * (t' + 1)) := by
            rw [show 2 * (t' + 1) = 2 * t' + 1 + 1 by omega]
            exact (hrc.trans (.single_gate hXn0_W hZM_mem hcap1)).trans
              (.single_gate (old_mem hXn01_W) (old_mem hZM_mem) hcap2)
          refine ⟨Wc2, hrstep, fun c hc => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hc) with rfl | hlt
          · exact ⟨old_mem (hmul1 ▸ new_mem _ _), hmul2 ▸ new_mem _ _⟩
          · exact ⟨old_mem (old_mem (hmemc c hlt).1), old_mem (old_mem (hmemc c hlt).2)⟩
      obtain ⟨Wc, hrc, hmemc⟩ := hbuild_c (S m) le_rfl
      -- Step C: if short layer, also build X^{γ_{s,c}}, X^{γ_{s,c} + n_s + c*M}, X^{γ_{s,c} + n_{s+1}}
      have hbuild_short : ∃ (Ws : Register (Param (ParamIdx m i spec))) (ms : ℕ),
          ms ≤ (if depth m - 6 - tail m ≤ k then S m * (2 * depth m + 67) else 0) ∧
          Reachable (R m i) (MvPolynomial.X .eps) Wc Ws ms ∧
          ∀ (c : Fin (S m)) (l : Fin (repeats m i)),
            liftP (σ := ParamIdx m i spec) (layerA m i α β k c l.val) ∈ Ws ∧
            liftP (σ := ParamIdx m i spec) (layerD m i α β k c l.val) ∈ Ws ∧
            liftP (σ := ParamIdx m i spec) (layerA m i α β k c l.val) *
              liftP (σ := ParamIdx m i spec) (layerD m i α β k c l.val) ∈ Ws := by
        by_cases hlong : k < depth m - 6 - tail m
        · refine ⟨Wc, 0, by simp [show ¬ depth m - 6 - tail m ≤ k by omega], .refl Wc, fun c l => ?_⟩
          have hXnc : (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) ∈ Wc :=
            (hmemc c.val c.isLt).1
          have hXncn1 : (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + c.val * repeats m i + nAt m i (7 + k + 1)) ∈ Wc :=
            (hmemc c.val c.isLt).2
          have hXeW : (X : (Param (ParamIdx m i spec))[X]) ^ eAt m i (7 + k) ∈ Wc :=
            hrc.le (hr5.le (hr4.le (hr3.le hXe)))
          have hXn1W : (X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k + 1) ∈ Wc :=
            hrc.le (hr5.le (hr4.le hXn1))
          have hXen1W : (X : (Param (ParamIdx m i spec))[X]) ^ (eAt m i (7 + k) + nAt m i (7 + k + 1)) ∈ Wc :=
            hrc.le hXen1
          have hA_m : liftP (σ := ParamIdx m i spec) (layerA m i α β k c l.val) ∈ Wc := by
            unfold layerA; simp only [hlong, ↓reduceIte, liftP, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
            rw [← smul_eq_C_mul, ← smul_eq_C_mul]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ hXnc) (Submodule.smul_mem _ _ hXeW)
          have hD_m : liftP (σ := ParamIdx m i spec) (layerD m i α β k c l.val) ∈ Wc := by
            unfold layerD; simp only [hlong, ↓reduceIte, liftP, Polynomial.map_mul,
              Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
            rw [← smul_eq_C_mul]
            exact Submodule.smul_mem _ _ hXn1W
          refine ⟨hA_m, hD_m, ?_⟩
          unfold layerA layerD
          simp only [hlong, ↓reduceIte, liftP, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
          have hAD_eq :
              (C (MvPolynomial.C (theta α β l.val)) * X ^ (nAt m i (7 + k) + c.val * repeats m i) +
               C (MvPolynomial.C (1 - theta α β l.val)) * X ^ eAt m i (7 + k)) *
              (C (MvPolynomial.C (1 - theta α β l.val)) * X ^ nAt m i (7 + k + 1)) =
              (MvPolynomial.C (theta α β l.val * (1 - theta α β l.val)) : Param (ParamIdx m i spec)) •
                (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + c.val * repeats m i + nAt m i (7 + k + 1)) +
              (MvPolynomial.C ((1 - theta α β l.val) * (1 - theta α β l.val)) : Param (ParamIdx m i spec)) •
                (X : (Param (ParamIdx m i spec))[X]) ^ (eAt m i (7 + k) + nAt m i (7 + k + 1)) := by
            simp only [smul_eq_C_mul, pow_add, map_mul]; ring
          rw [hAD_eq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hXncn1) (Submodule.smul_mem _ _ hXen1W)
        · have hge : depth m - 6 - tail m ≤ k := by omega
          have hstep_lt : k - (depth m - 6 - tail m) < tail m := by omega
          set step : Fin (tail m) := ⟨k - (depth m - 6 - tail m), hstep_lt⟩
          have hstep_ind : ∀ t ≤ S m,
              ∃ (Ws : Register (Param (ParamIdx m i spec))) (ms : ℕ),
                ms ≤ t * (2 * depth m + 67) ∧
                Reachable (R m i) (MvPolynomial.X .eps) Wc Ws ms ∧
                ∀ (c : Fin (S m)), c.val < t →
                  (X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i c step ∈ Ws ∧
                  (X : (Param (ParamIdx m i spec))[X]) ^ (jumpGamma m i c step + (nAt m i (7 + k) + c.val * repeats m i)) ∈ Ws ∧
                  (X : (Param (ParamIdx m i spec))[X]) ^ (jumpGamma m i c step + nAt m i (7 + k + 1)) ∈ Ws := by
            intro t ht
            induction t with
            | zero => exact ⟨Wc, 0, by simp, .refl Wc, fun c hc => by omega⟩
            | succ t' iht =>
              obtain ⟨Ws, ms, hms, hrs, hmems⟩ := iht (by omega)
              set ct : Fin (S m) := ⟨t', by omega⟩
              have hjle : jumpGamma m i ct step ≤ bCap m i (6 + k) := by
                have hj := h.jump_le ct step
                have hdl := h.room.depth_lower
                have heq : depth m - tail m + step.val = 6 + k := by
                  have hsub : ∀ D T k : ℕ, 6 + T ≤ D → D - 6 - T ≤ k → D - T + (k - (D - 6 - T)) = 6 + k := by
                    intro D T k _ _; omega
                  exact hsub (depth m) (tail m) k (by omega) hge
                rwa [heq] at hj
              obtain ⟨Ws1, m1', hm1', hr1', hXg⟩ := reachable_monomial_from_stage0 h s0
                (hW5_s0.trans (hrc.trans hrs).le) (jumpGamma m i ct step) (by omega)
              have hXnc_W : (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + ct.val * repeats m i) ∈ Ws1 :=
                hr1'.le (hrs.le (hmemc ct.val ct.isLt).1)
              have hXn1_W : (X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k + 1) ∈ Ws1 :=
                hr1'.le (hrs.le (hrc.le (hr5.le (hr4.le hXn1))))
              have hnc_le : nAt m i (7 + k) + ct.val * repeats m i ≤ bCap m i (6 + k) := by
                have hcA : ct.val * repeats m i ≤ A m i := by unfold A; exact Nat.mul_le_mul_right _ (le_of_lt ct.isLt)
                have := nAt_succ m i (s := 7 + k) (by omega); omega
              have hmul1 : (X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i ct step *
                  X ^ (nAt m i (7 + k) + ct.val * repeats m i) =
                  X ^ (jumpGamma m i ct step + (nAt m i (7 + k) + ct.val * repeats m i)) := (pow_add _ _ _).symm
              have hcap1 : ((X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i ct step *
                  X ^ (nAt m i (7 + k) + ct.val * repeats m i)).natDegree ≤ R m i := by
                rw [hmul1]; exact (natDegree_X_pow_le _).trans (by omega)
              set Ws2 := adjoin Ws1 ((X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i ct step *
                  X ^ (nAt m i (7 + k) + ct.val * repeats m i))
              have hmul2 : (X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i ct step *
                  X ^ nAt m i (7 + k + 1) =
                  X ^ (jumpGamma m i ct step + nAt m i (7 + k + 1)) := (pow_add _ _ _).symm
              have hcap2 : ((X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i ct step *
                  X ^ nAt m i (7 + k + 1)).natDegree ≤ R m i := by
                rw [hmul2]; exact (natDegree_X_pow_le _).trans (by omega)
              set Ws3 := adjoin Ws2 ((X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i ct step *
                  X ^ nAt m i (7 + k + 1))
              refine ⟨Ws3, ms + m1' + 1 + 1, ?_,
                ((hrs.trans hr1').trans (.single_gate hXg hXnc_W hcap1)).trans
                  (.single_gate (old_mem hXg) (old_mem hXn1_W) hcap2),
                fun c hc => ?_⟩
              · rw [Nat.succ_mul]; omega
              · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hc) with heq | hlt
                · have hceq : c = ct := Fin.ext heq
                  subst hceq
                  exact ⟨old_mem (old_mem hXg), old_mem (hmul1 ▸ new_mem _ _), hmul2 ▸ new_mem _ _⟩
                · have hp := hmems c hlt
                  exact ⟨old_mem (old_mem (hr1'.le hp.1)), old_mem (old_mem (hr1'.le hp.2.1)),
                    old_mem (old_mem (hr1'.le hp.2.2))⟩
          obtain ⟨Ws, ms, hms, hrs, hmems⟩ := hstep_ind (S m) le_rfl
          refine ⟨Ws, ms, by simp [hge, hms], hrs, fun c l => ?_⟩
          have hc_mem := hmems c c.isLt
          have hXnc_W : (X : (Param (ParamIdx m i spec))[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) ∈ Ws :=
            hrs.le (hmemc c.val c.isLt).1
          have hXn1_W : (X : (Param (ParamIdx m i spec))[X]) ^ nAt m i (7 + k + 1) ∈ Ws :=
            hrs.le (hrc.le (hr5.le (hr4.le hXn1)))
          have hA_m : liftP (σ := ParamIdx m i spec) (layerA m i α β k c l.val) ∈ Ws := by
            unfold layerA; simp only [hlong, ↓reduceIte, hstep_lt, ↓reduceDIte, liftP,
              Polynomial.map_pow, Polynomial.map_X]
            exact hc_mem.1
          have hD_m : liftP (σ := ParamIdx m i spec) (layerD m i α β k c l.val) ∈ Ws := by
            unfold layerD; simp only [hlong, ↓reduceIte, liftP, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
            rw [← smul_eq_C_mul, ← smul_eq_C_mul]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ hXnc_W) (Submodule.smul_mem _ _ hXn1_W)
          refine ⟨hA_m, hD_m, ?_⟩
          unfold layerA layerD
          simp only [hlong, ↓reduceIte, hstep_lt, ↓reduceDIte, liftP, Polynomial.map_add,
            Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
          have hAD_eq :
              (X : (Param (ParamIdx m i spec))[X]) ^ jumpGamma m i c step *
              (C (MvPolynomial.C (theta α β l.val)) * X ^ (nAt m i (7 + k) + c.val * repeats m i) +
               C (MvPolynomial.C (1 - theta α β l.val)) * X ^ nAt m i (7 + k + 1)) =
              (MvPolynomial.C (theta α β l.val) : Param (ParamIdx m i spec)) •
                (X : (Param (ParamIdx m i spec))[X]) ^ (jumpGamma m i c step + (nAt m i (7 + k) + c.val * repeats m i)) +
              (MvPolynomial.C (1 - theta α β l.val) : Param (ParamIdx m i spec)) •
                (X : (Param (ParamIdx m i spec))[X]) ^ (jumpGamma m i c step + nAt m i (7 + k + 1)) := by
            simp only [smul_eq_C_mul, pow_add]; ring
          rw [hAD_eq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hc_mem.2.1) (Submodule.smul_mem _ _ hc_mem.2.2)
      obtain ⟨Ws, ms, hms, hrs, hAD_mem⟩ := hbuild_short
      have hWs_Vk : Vk ≤ Ws := ((hr_base.trans hrc).trans hrs).le
      have hWs_s1 : s1.V ≤ Ws := hrk.le.trans hWs_Vk
      have hWs_s0 : s0.V ≤ Ws := s1.reach.le.trans hWs_s1
      -- Step D: compute all A = S * M pairs (c, l) for chainReg (k + 1) c l in A m i gates!
      have hpair_build : ∀ (pairs : List (Fin (S m) × Fin (repeats m i))),
          ∃ Wp : Register (Param (ParamIdx m i spec)),
            Reachable (R m i) (MvPolynomial.X .eps) Ws Wp pairs.length ∧
            ∀ p ∈ pairs, chainReg m i spec α β (k + 1) p.1 p.2 ∈ Wp := by
        intro pairs
        induction pairs with
        | nil => exact ⟨Ws, .refl Ws, fun _ hp => by simp at hp⟩
        | cons p ps ihp =>
          obtain ⟨Wp, hrp, hmemp⟩ := ihp
          set c := p.1
          set l := p.2
          have hAD := hAD_mem c l
          have hWp_s0 : s0.V ≤ Wp := hWs_s0.trans hrp.le
          have hWp_s1 : s1.V ≤ Wp := hWs_s1.trans hrp.le
          have hWp_Vk : Vk ≤ Wp := hWs_Vk.trans hrp.le
          have hXl_W : (X : (Param (ParamIdx m i spec))[X]) ^ l.val ∈ Wp := by
            have hl_le : l.val ≤ A₀ m i := by
              have h1 : l.val < repeats m i := l.isLt
              have h2 : repeats m i ≤ M₀ m i := by
                unfold M₀; simpa using Nat.mul_le_mul_right (repeats m i) (Nat.pos_of_mul_pos_right hM0_pos)
              have h3 : M₀ m i ≤ A₀ m i := by
                unfold A₀; have hw0 : 1 ≤ (table i).width 0 := by fin_cases i <;> decide
                simpa using Nat.mul_le_mul_right (M₀ m i) hw0
              omega
            exact hWp_s0 (s0.A0_mem l.val hl_le)
          have hprev_mem : ∀ r < nAt m i (7 + k),
              (if hr : r < n₇ m i then
                if hM0 : 0 < M₀ m i then
                  tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                    ⟨(r % M₀ m i) / repeats m i, by
                      have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
                else 0
              else
                if hA : 0 < A m i then
                  if hq : (r - n₇ m i) / A m i < k then
                    chainReg m i spec α β ((r - n₇ m i) / A m i + 1)
                      ⟨((r - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                        have : (r - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                        rwa [mul_comm])⟩
                      ⟨((r - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                  else 0
                else 0) ∈ Wp := by
            intro r hr
            by_cases hr7 : r < n₇ m i
            · simp only [hr7, ↓reduceDIte, hM0_pos]
              have hdiv : r / M₀ m i < spec.N := by
                rw [hN]; exact Nat.div_lt_of_lt_mul (by unfold n₇ at hr7; rwa [mul_comm])
              exact hWp_s1 (s1.reg_mem _ hdiv _ _)
            · simp only [hr7, ↓reduceDIte, hA_pos]
              split_ifs with hq
              · exact hWp_Vk (hmemk _ (by omega) _ _)
              · exact Submodule.zero_mem _
          -- Show F, G ∈ Wp and raw degree cap ≤ R m i
          let prevReg (r : ℕ) : (Param (ParamIdx m i spec))[X] :=
            if hr : r < n₇ m i then
              if hM0 : 0 < M₀ m i then
                tmplReg m i spec α β (r / M₀ m i) ⟨r % repeats m i, Nat.mod_lt _ (by unfold M₀ at hM0; exact Nat.pos_of_mul_pos_left hM0)⟩
                  ⟨(r % M₀ m i) / repeats m i, by
                    have : r % M₀ m i < J m i * repeats m i := Nat.mod_lt _ hM0
                    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              else 0
            else
              if hA : 0 < A m i then
                if hq : (r - n₇ m i) / A m i < k then
                  chainReg m i spec α β ((r - n₇ m i) / A m i + 1)
                    ⟨((r - n₇ m i) % A m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                      have : (r - n₇ m i) % A m i < S m * repeats m i := Nat.mod_lt _ hA
                      rwa [mul_comm])⟩
                    ⟨((r - n₇ m i) % A m i) % repeats m i, Nat.mod_lt _ (by unfold A at hA; exact Nat.pos_of_mul_pos_left hA)⟩
                else 0
              else 0
          let f_lin : (Param (ParamIdx m i spec))[X] :=
            (if k = 0 then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
                (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else
              ∑ reg : Fin (U m i),
                if reg.val < nAt m i (7 + k) then
                  (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
                else 0) +
            (if hshort : depth m - 6 - tail m ≤ k then
              let step := k - (depth m - 6 - tail m)
              if hs : step < tail m + 1 then
                diagPiecePoly m i spec c ⟨step, hs⟩ l
              else 0
            else 0)
          let g_lin : (Param (ParamIdx m i spec))[X] :=
            ∑ reg : Fin (U m i),
              if reg.val < nAt m i (7 + k) then
                (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) • prevReg reg.val
              else 0
          let F : (Param (ParamIdx m i spec))[X] :=
            if k < depth m - 6 - tail m then
              C (MvPolynomial.C (theta α β l.val)) * (X : (Param (ParamIdx m i spec))[X]) ^ l.val +
              C (MvPolynomial.C (1 - theta α β l.val)) * chainReg m i spec α β k c l + f_lin
            else
              chainReg m i spec α β k c l + f_lin
          let G : (Param (ParamIdx m i spec))[X] :=
            if k < depth m - 6 - tail m then g_lin
            else (X : (Param (ParamIdx m i spec))[X]) ^ l.val + g_lin
          have hflin_mem : f_lin ∈ Wp := by
            refine Submodule.add_mem _ ?_ ?_
            · by_cases hk0 : k = 0
              · simp only [hk0, ↓reduceIte]
                refine Submodule.sum_mem _ fun l' _ => Submodule.sum_mem _ fun inst' _ =>
                  Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hWp_s1 (s1.reg_mem _ t.isLt l' inst'))
              · simp only [hk0, ↓reduceIte]
                refine Submodule.sum_mem _ fun reg _ => ?_
                by_cases hreg : reg.val < nAt m i (7 + k)
                · simp only [hreg, ↓reduceIte]; exact Submodule.smul_mem _ _ (hprev_mem reg.val hreg)
                · simp only [hreg, ↓reduceIte]; exact Submodule.zero_mem _
            · by_cases hshort : depth m - 6 - tail m ≤ k
              · simp only [hshort, ↓reduceDIte]
                by_cases hs : k - (depth m - 6 - tail m) < tail m + 1
                · simp only [hs, ↓reduceDIte]; exact diagPiecePoly_mem s0 hWp_s0 c ⟨k - (depth m - 6 - tail m), hs⟩ l
                · simp only [hs, ↓reduceDIte]; exact Submodule.zero_mem _
              · simp only [hshort, ↓reduceDIte]; exact Submodule.zero_mem _
          have hglin_mem : g_lin ∈ Wp := by
            refine Submodule.sum_mem _ fun reg _ => ?_
            by_cases hreg : reg.val < nAt m i (7 + k)
            · simp only [hreg, ↓reduceIte]; exact Submodule.smul_mem _ _ (hprev_mem reg.val hreg)
            · simp only [hreg, ↓reduceIte]; exact Submodule.zero_mem _
          have hF_mem : F ∈ Wp := by
            dsimp only [F]
            by_cases hlong : k < depth m - 6 - tail m
            · simp only [hlong, ↓reduceIte]
              refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) hflin_mem
              · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hXl_W
              · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hWp_Vk (hmemk k le_rfl c l))
            · simp only [hlong, ↓reduceIte]
              exact Submodule.add_mem _ (hWp_Vk (hmemk k le_rfl c l)) hflin_mem
          have hG_mem : G ∈ Wp := by
            dsimp only [G]
            by_cases hlong : k < depth m - 6 - tail m
            · simp only [hlong, ↓reduceIte]; exact hglin_mem
            · simp only [hlong, ↓reduceIte]; exact Submodule.add_mem _ hXl_W hglin_mem
          have hA_d : (liftP (σ := ParamIdx m i spec) (layerA m i α β k c l.val)).natDegree ≤ bCap m i (6 + k) := by
            refine (natDegree_liftP_le _).trans ?_
            unfold layerA
            by_cases hlong : k < depth m - 6 - tail m
            · simp only [hlong, ↓reduceIte]
              have hnc : nAt m i (7 + k) + c.val * repeats m i ≤ bCap m i (6 + k) := by
                have hcA : c.val * repeats m i ≤ A m i := by unfold A; exact Nat.mul_le_mul_right _ (le_of_lt c.isLt)
                have := nAt_succ m i (s := 7 + k) (by omega); omega
              exact (natDegree_add_le _ _).trans (max_le
                ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hnc))
                ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans he_le)))
            · simp only [hlong, ↓reduceIte]
              by_cases hs : k - (depth m - 6 - tail m) < tail m
              · simp only [hs, ↓reduceDIte]
                refine (natDegree_X_pow_le _).trans ?_
                have hj := h.jump_le c ⟨k - (depth m - 6 - tail m), hs⟩
                have hsub : ∀ D T k : ℕ, 6 + T ≤ D → D - 6 - T ≤ k → D - T + (k - (D - 6 - T)) = 6 + k := by
                  intro D T k _ _; omega
                have heq : depth m - tail m + (k - (depth m - 6 - tail m)) = 6 + k :=
                  hsub (depth m) (tail m) k (by omega) (by omega)
                rwa [heq] at hj
              · simp only [hs, ↓reduceDIte, natDegree_zero, Nat.zero_le]
          have hD_d : (liftP (σ := ParamIdx m i spec) (layerD m i α β k c l.val)).natDegree ≤ bCap m i (6 + k) := by
            refine (natDegree_liftP_le _).trans ?_
            unfold layerD
            by_cases hlong : k < depth m - 6 - tail m
            · simp only [hlong, ↓reduceIte]
              exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hn1_le)
            · simp only [hlong, ↓reduceIte]
              have hnc : nAt m i (7 + k) + c.val * repeats m i ≤ bCap m i (6 + k) := by
                have hcA : c.val * repeats m i ≤ A m i := by unfold A; exact Nat.mul_le_mul_right _ (le_of_lt c.isLt)
                have := nAt_succ m i (s := 7 + k) (by omega); omega
              exact (natDegree_add_le _ _).trans (max_le
                ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hnc))
                ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hn1_le)))
          have hprev_d : ∀ r < nAt m i (7 + k), (prevReg r).natDegree ≤ bCap m i (6 + k) := by
            intro r hr
            dsimp only [prevReg]
            by_cases hr7 : r < n₇ m i
            · simp only [hr7, ↓reduceDIte, hM0_pos]
              have hdiv : r / M₀ m i < spec.N := by
                rw [hN]; exact Nat.div_lt_of_lt_mul (by unfold n₇ at hr7; rwa [mul_comm])
              exact (le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β hdiv _ _)).trans (bCap_mono m i (by omega))
            · simp only [hr7, ↓reduceDIte, hA_pos]
              by_cases hq : (r - n₇ m i) / A m i < k
              · simp only [hq, ↓reduceDIte]
                exact (le_of_lt (natDegree_chainReg_lt h hwf hdeg hN hu α β _ (by omega) _ _)).trans (bCap_mono m i (by omega))
              · simp only [hq, ↓reduceDIte, natDegree_zero, Nat.zero_le]
          have hXl_d : ((X : (Param (ParamIdx m i spec))[X]) ^ l.val).natDegree ≤ bCap m i (6 + k) := by
            have hl_le : l.val ≤ bCap m i 6 := by
              have h1 : l.val < repeats m i := l.isLt
              have h2 : repeats m i ≤ M₀ m i := by
                unfold M₀; simpa using Nat.mul_le_mul_right (repeats m i) (Nat.pos_of_mul_pos_right hM0_pos)
              have h3 : M₀ m i ≤ bCap m i 6 := by
                unfold bCap; simp only [Nat.sub_self, pow_zero, mul_one]
                have hcap : 1 ≤ (table i).cap := by fin_cases i <;> decide
                simpa using Nat.mul_le_mul_right (M₀ m i) hcap
              omega
            exact (natDegree_X_pow_le _).trans (hl_le.trans (bCap_mono m i (by omega)))
          have hflin_d : f_lin.natDegree ≤ bCap m i (6 + k) := by
            refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
            · by_cases hk0 : k = 0
              · simp only [hk0, ↓reduceIte]
                refine natDegree_sum_le_of_forall_le _ _ fun l' _ =>
                  natDegree_sum_le_of_forall_le _ _ fun inst' _ =>
                    natDegree_sum_le_of_forall_le _ _ fun t _ =>
                      (natDegree_smul_le _ _).trans ((le_of_lt (natDegree_tmplReg_lt_bCap6 h hwf hdeg α β t.isLt l' inst')).trans (bCap_mono m i (by omega)))
              · simp only [hk0, ↓reduceIte]
                refine natDegree_sum_le_of_forall_le _ _ fun reg _ => ?_
                by_cases hreg : reg.val < nAt m i (7 + k)
                · simp only [hreg, ↓reduceIte]; exact (natDegree_smul_le _ _).trans (hprev_d reg.val hreg)
                · simp only [hreg, ↓reduceIte, natDegree_zero, Nat.zero_le]
            · by_cases hshort : depth m - 6 - tail m ≤ k
              · simp only [hshort, ↓reduceDIte]
                by_cases hs : k - (depth m - 6 - tail m) < tail m + 1
                · simp only [hs, ↓reduceDIte]
                  set step : Fin (tail m + 1) := ⟨k - (depth m - 6 - tail m), hs⟩
                  by_cases hw0 : chunkPieceW m i c.val step = 0
                  · have hz : diagPiecePoly m i spec c step l = 0 := by
                      unfold diagPiecePoly; exact Finset.sum_eq_zero fun j _ => by simp [hw0]
                    rw [hz]; simp
                  · refine (le_of_lt (natDegree_diagPiecePoly_lt hM_pos c step l (by omega))).trans ?_
                    by_cases h0 : step.val = 0
                    · have hst0 : step = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
                      rw [hst0]
                      have h1 := longWidth_le_bCap_s0 h c.val
                      have hsub : ∀ D T k : ℕ, 6 + T ≤ D → D - 6 - T ≤ k → k - (D - 6 - T) = 0 → D - T = 6 + k := by
                        intro D T k _ _ _; omega
                      have h2 : depth m - tail m = 6 + k := hsub (depth m) (tail m) k (by omega) hshort h0
                      rwa [h2] at h1
                    · have hsp : step.val - 1 < tail m := by omega
                      have hst_eq : step = (⟨step.val - 1, hsp⟩ : Fin (tail m)).succ := Fin.ext (by simp; omega)
                      rw [hst_eq]
                      have h1 := (h.jump_ge c ⟨step.val - 1, hsp⟩).trans (h.jump_le c ⟨step.val - 1, hsp⟩)
                      have hsub : ∀ D T k : ℕ, 6 + T ≤ D → D - 6 - T ≤ k → 0 < k - (D - 6 - T) →
                          D - T + (k - (D - 6 - T) - 1) ≤ 6 + k := by intro D T k _ _ _; omega
                      exact h1.trans (bCap_mono m i (hsub (depth m) (tail m) k (by omega) hshort (by dsimp only [step] at h0; omega)))
                · simp only [hs, ↓reduceDIte, natDegree_zero, Nat.zero_le]
              · simp only [hshort, ↓reduceDIte, natDegree_zero, Nat.zero_le]
          have hglin_d : g_lin.natDegree ≤ bCap m i (6 + k) := by
            refine natDegree_sum_le_of_forall_le _ _ fun reg _ => ?_
            by_cases hreg : reg.val < nAt m i (7 + k)
            · simp only [hreg, ↓reduceIte]; exact (natDegree_smul_le _ _).trans (hprev_d reg.val hreg)
            · simp only [hreg, ↓reduceIte, natDegree_zero, Nat.zero_le]
          have hF_d : F.natDegree ≤ bCap m i (6 + k) := by
            have hYp := le_of_lt (natDegree_chainReg_lt h hwf hdeg hN hu α β k (by omega) c l)
            dsimp only [F]
            by_cases hlong : k < depth m - 6 - tail m
            · simp only [hlong, ↓reduceIte]
              exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
                ((natDegree_C_mul_le _ _).trans hXl_d) ((natDegree_C_mul_le _ _).trans hYp))) hflin_d)
            · simp only [hlong, ↓reduceIte]
              exact (natDegree_add_le _ _).trans (max_le hYp hflin_d)
          have hG_d : G.natDegree ≤ bCap m i (6 + k) := by
            dsimp only [G]
            by_cases hlong : k < depth m - 6 - tail m
            · simp only [hlong, ↓reduceIte]; exact hglin_d
            · simp only [hlong, ↓reduceIte]
              exact (natDegree_add_le _ _).trans (max_le hXl_d hglin_d)
          have hraw_cap : ((liftP (layerA m i α β k c l.val) + (MvPolynomial.X ParamIdx.eps : Param (ParamIdx m i spec)) • G) *
              (liftP (layerD m i α β k c l.val) + (MvPolynomial.X ParamIdx.eps : Param (ParamIdx m i spec)) • F)).natDegree ≤ R m i := by
            refine natDegree_mul_le.trans ((Nat.add_le_add
              ((natDegree_add_le _ _).trans (max_le hA_d ((natDegree_smul_le _ _).trans hG_d)))
              ((natDegree_add_le _ _).trans (max_le hD_d ((natDegree_smul_le _ _).trans hF_d)))).trans ?_)
            omega
          have hstep1 := Reachable.single_step (hrp.le hAD.1)
            (hrp.le hAD.2.1) (hrp.le hAD.2.2) hF_mem hG_mem hraw_cap
          have hreg_eq : chainReg m i spec α β (k + 1) c l =
              corrected (MvPolynomial.X ParamIdx.eps)
                (liftP (layerA m i α β k c l.val))
                (liftP (layerD m i α β k c l.val)) F G := by
            rw [chainReg]; simp only [hk, ↓reduceDIte]; rfl
          refine ⟨adjoin Wp (chainReg m i spec α β (k + 1) c l),
            by rw [List.length_cons, hreg_eq]; exact hrp.trans hstep1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact new_mem _ _
          · exact old_mem (hmemp q hq')
      let allPairs : List (Fin (S m) × Fin (repeats m i)) :=
        (List.finRange (S m)).flatMap fun c => (List.finRange (repeats m i)).map fun l => (c, l)
      have hall_len : allPairs.length = A m i := by
        simp [allPairs, List.length_flatMap, List.map_const', List.sum_replicate, A]
      have hall_mem : ∀ c l, (c, l) ∈ allPairs := fun c l => by simp [allPairs]
      obtain ⟨Wp, hrp, hmemp⟩ := hpair_build allPairs
      rw [hall_len] at hrp
      set ov_new := ovk + (m1 + m2 + m3 + m4 + m5 + 2 * S m + ms)
      have hov_new : ov_new ≤ (k + 1) * (5 * (2 * depth m + 65) + 2 * S m) +
          (k + 1 - (depth m - 6 - tail m)) * S m * (2 * depth m + 67) := by
        dsimp only [ov_new]
        have hstep_b : m1 + m2 + m3 + m4 + m5 + 2 * S m ≤ 5 * (2 * depth m + 65) + 2 * S m := by omega
        set B1 := 5 * (2 * depth m + 65) + 2 * S m
        set B2 := S m * (2 * depth m + 67)
        have hsucc1 : (k + 1) * B1 = k * B1 + B1 := Nat.succ_mul k B1
        by_cases hge : depth m - 6 - tail m ≤ k
        · simp only [hge, ↓reduceIte] at hms
          have hsub : k + 1 - (depth m - 6 - tail m) = (k - (depth m - 6 - tail m)) + 1 := by omega
          have hsucc2 : ((k - (depth m - 6 - tail m)) + 1) * S m * (2 * depth m + 67) =
              (k - (depth m - 6 - tail m)) * S m * (2 * depth m + 67) + B2 := by
            rw [Nat.succ_mul, Nat.add_mul]
          rw [hsucc1, hsub, hsucc2]
          exact Nat.le_trans (Nat.add_le_add hovk (Nat.add_le_add hstep_b hms)) (by omega)
        · simp only [hge, ↓reduceIte] at hms
          have hsub1 : k - (depth m - 6 - tail m) = 0 := by omega
          have hsub2 : k + 1 - (depth m - 6 - tail m) = 0 := by omega
          rw [hsub1, zero_mul, zero_mul, add_zero] at hovk
          rw [hsub2, zero_mul, zero_mul, add_zero, hsucc1]
          exact Nat.le_trans (Nat.add_le_add hovk (Nat.add_le_add hstep_b hms)) (by omega)
      have hr_total : Reachable (R m i) (MvPolynomial.X .eps) s1.V Wp ((k + 1) * A m i + ov_new) := by
        have hcnt : (k * A m i + ovk) + (m1 + m2 + m3 + m4 + m5) + 2 * S m + ms + A m i =
            (k + 1) * A m i + ov_new := by
          dsimp only [ov_new]; rw [Nat.succ_mul]; ring
        rw [← hcnt]
        exact (((hrk.trans hr_base).trans hrc).trans hrs).trans hrp
      refine ⟨Wp, ov_new, hov_new, hr_total, fun j hj c l => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hmemp (c, l) (hall_mem c l)
      · exact hrp.le (hWs_Vk (hmemk j (Nat.lt_succ_iff.mp hlt) c l))
  obtain ⟨V2, ov, hov, hr2, hmem2⟩ := hind (depth m - 6) le_rfl
  have hsub : depth m - 6 - (depth m - 6 - tail m) = tail m := by omega
  rw [hsub] at hov
  exact ⟨{
    V := V2
    overhead := ov
    reach := hr2
    overhead_le := hov
    chain_mem := hmem2
  }⟩

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
