module

public import Ch6Upper.SevenEdges41Cert
public import Spectra.Locus
public import RealDegrees.Transfer
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Leaf C: Seven-Product Boundary Edges at Degrees 41 and 43

Formalizes `REAL-SPECTRA-67.md` §1 and `real67_edges.py` (pp. 117, 119):
1. Actual 7-product monomial chain `2, 3, 5, 10, 20, 40, 43` reaching `X^43`, proving
   `Computes (inputs ℝ) 7 (X^43)` and `(exactOutputs 7 43).Nonempty`.
2. Ordinary monic-factor 7-gate `RealDegrees.Program` for the specified degree-41 word
   `((1, 1), (2, 2), (4, 1), (5, 4), (9, 9), (18, 18), (36, 5))` (`45` parameters),
   proving `Computes (inputs ℝ) 7` and `natDegree ≤ 41` for all parameters.
3. Exact rank-42 verification over BOTH primes `127` and `257` for BOTH the coefficient
   Jacobian and the 42-point evaluation Jacobian (`x = 0..41`) at the `seed = 1` witnesses.
4. Real Fréchet derivative surjectivity (rank `42`), open image in exact-degree-41 space,
   `HasOpen 7 41`, and `NoIdentity 7 41` (making no claim of global density at `41`).
-/

@[expose] public section

namespace Ch6Upper.SevenEdges

open Polynomial MultiplicationBudget MultiplicationBudget.Spectra AlgebraicBoundary
open MultiplicationBudget.RealDegrees
open scoped Matrix

/-! ### 1. Ring Homomorphism Transfer for `RealDegrees.Program` -/

theorem values_map_ringHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : Program) (w : ℕ → A) {n : ℕ} (i : Fin n) :
    φ (values c w i) = values c (fun k => φ (w k)) i :=
  values_rel (fun a b => φ a = b) (map_zero φ) (map_one φ)
    (fun {_ _ _ _} h1 h2 => by rw [map_add, h1, h2])
    (fun {_ _ _ _} h1 h2 => by rw [map_mul, h1, h2])
    w (fun k => φ (w k)) (fun _ => rfl) c i

theorem readPoly_natDegree_le_of_size {c : Program} {r : ℕ} (hs : size c ≤ r + 1)
    (w : ℕ → ℝ) : (Degree30.readPoly (coeffs c w)).natDegree ≤ r := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Degree30.read_coeff, List.getElem?_eq_none (by rw [length_eq]; omega)]
  rfl

/-! ### 2. `X^43` via the 7-Product Monomial Chain `2, 3, 5, 10, 20, 40, 43` -/

def chain43Program : Program where
  word := [
    ([(0, none)], [(0, none)]),
    ([(0, none)], [(1, none)]),
    ([(0, none)], [(1, none)]),
    ([(0, none)], [(0, none)]),
    ([(0, none)], [(0, none)]),
    ([(0, none)], [(0, none)]),
    ([(0, none)], [(4, none)])
  ]
  output := [(0, none)]

theorem chain43_size : size chain43Program ≤ 43 + 1 := by decide +kernel

theorem chain43_values_int :
    (List.finRange 44).all (fun i : Fin 44 =>
      decide (values chain43Program (fun _ => (0 : ℤ)) i = if i.val = 43 then 1 else 0)) = true := by
  decide +kernel

theorem computes_X_pow_43 : Computes (inputs ℝ) 7 (X ^ 43 : ℝ[X]) := by
  have hcomp := computes chain43Program (fun _ => (0 : ℝ))
  have hlen : chain43Program.word.length = 7 := rfl
  rw [hlen] at hcomp
  have hall := chain43_values_int
  rw [List.all_eq_true] at hall
  have hmatch : Degree30.readPoly (coeffs chain43Program (fun _ => (0 : ℝ))) = (X ^ 43 : ℝ[X]) := by
    refine matches_poly chain43_size (fun _ => (0 : ℝ)) (X ^ 43 : ℝ[X])
      (by simp) (fun i => ?_)
    have hiZ := of_decide_eq_true (hall i (List.mem_finRange i))
    have htr := values_map_ringHom (Int.castRingHom ℝ) chain43Program (fun _ => (0 : ℤ)) i
    have h0 : (fun k => (Int.castRingHom ℝ) ((fun _ : ℕ => (0 : ℤ)) k)) = (fun _ : ℕ => (0 : ℝ)) := by
      funext _; simp
    rw [h0] at htr
    rw [← htr, hiZ]
    by_cases h43 : i.val = 43 <;> simp [h43, Polynomial.coeff_X_pow]
  rwa [hmatch] at hcomp

theorem exactOutputs_seven_43_nonempty : (exactOutputs 7 43).Nonempty := by
  refine ⟨fun i => (X ^ 43 : ℝ[X]).coeff i.val, ?_, X ^ 43, 7, le_rfl,
    computes_X_pow_43, natDegree_X_pow 43, fun _ => rfl⟩
  simp

/-! ### 3. Degree-41 Word `((1,1),(2,2),(4,1),(5,4),(9,9),(18,18),(36,5))` -/

def word41Program : Program where
  word := rawWord41
  output := rawOut41

theorem word41_size : size word41Program ≤ 41 + 1 := by decide +kernel

def extendWeights {A : Type*} [Zero A] (w : Fin 45 → A) (k : ℕ) : A :=
  if h : k < 45 then w ⟨k, h⟩ else 0

noncomputable def poly41Real (w : Fin 45 → ℝ) : ℝ[X] :=
  Degree30.readPoly (coeffs word41Program (extendWeights w))

noncomputable def coeffMap41 (w : Fin 45 → ℝ) : Fin 42 → ℝ :=
  fun i => values word41Program (extendWeights w) i

theorem poly41Real_computes (w : Fin 45 → ℝ) : Computes (inputs ℝ) 7 (poly41Real w) :=
  computes word41Program (extendWeights w)

theorem poly41Real_natDegree_le (w : Fin 45 → ℝ) : (poly41Real w).natDegree ≤ 41 :=
  readPoly_natDegree_le_of_size word41_size (extendWeights w)

theorem poly41Real_coeff (w : Fin 45 → ℝ) (i : Fin 42) :
    (poly41Real w).coeff i.val = coeffMap41 w i := by
  unfold poly41Real coeffMap41 values
  rw [Degree30.read_coeff]

/-! ### 4. Parametricity Bridge from `evalWord41JetsMod` to Exact Integer & Real Fréchet Derivatives -/

structure JetFin45 where
  val : ℤ
  grad : Fin 45 → ℤ

instance : Zero JetFin45 := ⟨⟨0, fun _ => 0⟩⟩
instance : One JetFin45 := ⟨⟨1, fun _ => 0⟩⟩
instance : Add JetFin45 := ⟨fun a b => ⟨a.val + b.val, fun j => a.grad j + b.grad j⟩⟩
instance : Mul JetFin45 := ⟨fun a b =>
  ⟨a.val * b.val, fun j => a.grad j * b.val + a.val * b.grad j⟩⟩

@[simp] lemma jetFin45_zero_val : (0 : JetFin45).val = 0 := rfl
@[simp] lemma jetFin45_zero_grad (j : Fin 45) : (0 : JetFin45).grad j = 0 := rfl
@[simp] lemma jetFin45_one_val : (1 : JetFin45).val = 1 := rfl
@[simp] lemma jetFin45_one_grad (j : Fin 45) : (1 : JetFin45).grad j = 0 := rfl

def jetFinParam (ws : List Nat) (k : ℕ) : JetFin45 :=
  if h : k < 45 then
    ⟨(ws.getD k 0 : ℤ), fun j => if j = ⟨k, h⟩ then 1 else 0⟩
  else
    0

noncomputable def clmOfJetFin (g : Fin 45 → ℤ) : (Fin 45 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j : Fin 45, (g j : ℝ) * v j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        dsimp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }

@[simp]
theorem clmOfJetFin_apply (g : Fin 45 → ℤ) (v : Fin 45 → ℝ) :
    clmOfJetFin g v = ∑ j : Fin 45, (g j : ℝ) * v j := rfl

def JetFinRealRel (ws : List Nat) (jf : JetFin45) (f : (Fin 45 → ℝ) → ℝ) : Prop :=
  (∀ u : Fin 45 → ℝ, AnalyticAt ℝ f u) ∧
  f (fun j : Fin 45 => (ws.getD j.val 0 : ℝ)) = (jf.val : ℝ) ∧
  HasFDerivAt f (clmOfJetFin jf.grad) (fun j : Fin 45 => (ws.getD j.val 0 : ℝ))

theorem jetFinRealRel_zero (ws : List Nat) : JetFinRealRel ws 0 (fun _ => 0) := by
  refine ⟨fun _ => analyticAt_const, by simp, ?_⟩
  have h0 : clmOfJetFin (0 : JetFin45).grad = 0 := by ext v; simp
  rw [h0]
  exact hasFDerivAt_const (0 : ℝ) _

theorem jetFinRealRel_one (ws : List Nat) : JetFinRealRel ws 1 (fun _ => 1) := by
  refine ⟨fun _ => analyticAt_const, by simp, ?_⟩
  have h0 : clmOfJetFin (1 : JetFin45).grad = 0 := by ext v; simp
  rw [h0]
  exact hasFDerivAt_const (1 : ℝ) _

theorem jetFinRealRel_add (ws : List Nat) {a c : JetFin45} {f g : (Fin 45 → ℝ) → ℝ}
    (hf : JetFinRealRel ws a f) (hg : JetFinRealRel ws c g) :
    JetFinRealRel ws (a + c) (fun u => f u + g u) := by
  refine ⟨fun u => (hf.1 u).add (hg.1 u), ?_, ?_⟩
  · change f _ + g _ = ((a.val + c.val : ℤ) : ℝ)
    rw [hf.2.1, hg.2.1, Int.cast_add]
  · have hclm : clmOfJetFin (a + c).grad = clmOfJetFin a.grad + clmOfJetFin c.grad := by
      ext v
      change (∑ j : Fin 45, ((a.grad j + c.grad j : ℤ) : ℝ) * v j) =
        (∑ j : Fin 45, (a.grad j : ℝ) * v j) + (∑ j : Fin 45, (c.grad j : ℝ) * v j)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hclm]
    exact hf.2.2.add hg.2.2

theorem jetFinRealRel_mul (ws : List Nat) {a c : JetFin45} {f g : (Fin 45 → ℝ) → ℝ}
    (hf : JetFinRealRel ws a f) (hg : JetFinRealRel ws c g) :
    JetFinRealRel ws (a * c) (fun u => f u * g u) := by
  refine ⟨fun u => (hf.1 u).mul (hg.1 u), ?_, ?_⟩
  · change f _ * g _ = ((a.val * c.val : ℤ) : ℝ)
    rw [hf.2.1, hg.2.1, Int.cast_mul]
  · have hmul := hf.2.2.mul hg.2.2
    rw [hf.2.1, hg.2.1] at hmul
    have hclm : clmOfJetFin (a * c).grad =
        (a.val : ℝ) • clmOfJetFin c.grad + (c.val : ℝ) • clmOfJetFin a.grad := by
      ext v
      change (∑ j : Fin 45, ((a.grad j * c.val + a.val * c.grad j : ℤ) : ℝ) * v j) =
        (a.val : ℝ) * (∑ j : Fin 45, (c.grad j : ℝ) * v j) +
          (c.val : ℝ) * (∑ j : Fin 45, (a.grad j : ℝ) * v j)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hclm]
    exact hmul

theorem jetFinRealRel_input (ws : List Nat) (k : ℕ) :
    JetFinRealRel ws (jetFinParam ws k) (fun u : Fin 45 → ℝ => extendWeights u k) := by
  by_cases hk : k < 45
  · let idx : Fin 45 := ⟨k, hk⟩
    let pr : (Fin 45 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 45 => ℝ) idx
    have hext : (fun u : Fin 45 → ℝ => extendWeights u k) = pr := by
      funext u; simp [extendWeights, hk, idx, pr]
    rw [hext]
    refine ⟨fun u => pr.analyticAt u, ?_, ?_⟩
    · simp [jetFinParam, hk, idx, pr]
    · have hclm : clmOfJetFin (jetFinParam ws k).grad = pr := by
        ext v
        rw [clmOfJetFin_apply]
        have hgrad : (jetFinParam ws k).grad = fun j : Fin 45 => if j = idx then (1 : ℤ) else 0 := by
          funext j; simp [jetFinParam, hk, idx]
        rw [hgrad, Finset.sum_eq_single idx]
        · simp [pr]
        · intro j _ hne; simp [hne]
        · intro habs; exact False.elim (habs (Finset.mem_univ idx))
      rw [hclm]
      exact pr.hasFDerivAt
  · have hext : (fun u : Fin 45 → ℝ => extendWeights u k) = fun _ => 0 := by
      funext u; simp [extendWeights, hk]
    rw [hext]
    simpa [jetFinParam, hk] using jetFinRealRel_zero ws

theorem jetFinRealRel_coeffMap41 (ws : List Nat) (i : Fin 42) :
    JetFinRealRel ws (values word41Program (jetFinParam ws) i) (fun u => coeffMap41 u i) := by
  let params (k : ℕ) : (Fin 45 → ℝ) → ℝ := fun u => extendWeights u k
  have hrel := values_rel (JetFinRealRel ws) (jetFinRealRel_zero ws) (jetFinRealRel_one ws)
    (fun {_ _ _ _} ha hb => jetFinRealRel_add ws ha hb)
    (fun {_ _ _ _} ha hb => jetFinRealRel_mul ws ha hb)
    (jetFinParam ws) params (jetFinRealRel_input ws) word41Program i
  have heq : values word41Program params i = (fun u => coeffMap41 u i) := by
    funext u
    exact values_rel (fun (f : (Fin 45 → ℝ) → ℝ) (a : ℝ) => f u = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2)
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      params (extendWeights u) (fun _ => rfl) word41Program i
  rwa [heq] at hrel

def JetModRel (p : ℕ) [NeZero p] (jm : Nat × List Nat) (jf : JetFin45) : Prop :=
  (jm.1 : ZMod p) = (jf.val : ZMod p) ∧
  ∀ j : Fin 45, ((jm.2.getD j.val 0 : Nat) : ZMod p) = (jf.grad j : ZMod p)

private lemma forall2_getD {α β : Type*} (R : α → β → Prop) {dA : α} {dB : β}
    (hd : R dA dB) {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (n : ℕ) :
    R (xs.getD n dA) (ys.getD n dB) := by
  induction h generalizing n with
  | nil => simpa [List.getD] using hd
  | cons hx _ ih =>
    cases n with
    | zero => simpa [List.getD] using hx
    | succ n => simpa [List.getD] using ih n

private lemma gAddMod_getD (p : ℕ) (a b : List Nat) (k : ℕ) :
    ((gAddMod p a b).getD k 0 : ZMod p) = (a.getD k 0 : ZMod p) + (b.getD k 0 : ZMod p) := by
  induction a generalizing b k with
  | nil => simp [gAddMod]
  | cons x xs ih =>
    cases b with
    | nil => simp [gAddMod]
    | cons y ys =>
      cases k with
      | zero => simp [gAddMod, List.getD, ZMod.natCast_mod]
      | succ k => simpa [gAddMod, List.getD] using ih ys k

private lemma pAddMod_inner_eq (p : ℕ) (a b : List Nat) :
    pAddMod.gAdd p a b = gAddMod p a b := by
  induction a generalizing b with
  | nil => simp [pAddMod.gAdd, gAddMod]
  | cons x xs ih =>
    cases b with
    | nil => simp [pAddMod.gAdd, gAddMod]
    | cons y ys => simp [pAddMod.gAdd, gAddMod, ih]

private lemma gScaleMod_getD (p c : ℕ) (g : List Nat) (k : ℕ) :
    ((gScaleMod p c g).getD k 0 : ZMod p) = (c : ZMod p) * (g.getD k 0 : ZMod p) := by
  unfold gScaleMod
  by_cases hc : c == 0
  · have hc0 : c = 0 := eq_of_beq hc
    subst hc0; simp [List.getD]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    induction g generalizing k with
    | nil => simp [List.getD]
    | cons x xs ih =>
      cases k with
      | zero => simp [List.getD, ZMod.natCast_mod]
      | succ k => simpa [List.getD] using ih k

private lemma jetUnitNat_getD (k m : ℕ) :
    (jetUnitNat k).getD m 0 = if m = k then 1 else 0 := by
  induction k generalizing m with
  | zero => cases m <;> simp [jetUnitNat, List.getD]
  | succ k ih =>
    cases m with
    | zero => simp [jetUnitNat, List.getD]
    | succ m => simpa [jetUnitNat, List.getD] using ih m

private lemma pAddMod_rel (p : ℕ) [NeZero p] {xs ys : List (Nat × List Nat)} {us vs : List JetFin45}
    (h1 : List.Forall₂ (JetModRel p) xs us) (h2 : List.Forall₂ (JetModRel p) ys vs) :
    List.Forall₂ (JetModRel p) (pAddMod p xs ys) (Degree30.padd us vs) := by
  induction h1 generalizing ys vs with
  | nil => simpa [pAddMod, Degree30.padd] using h2
  | @cons a u as us ha has ih =>
    cases h2 with
    | nil => simpa [pAddMod, Degree30.padd] using List.Forall₂.cons ha has
    | @cons b v bs vs hb hbs =>
      refine List.Forall₂.cons ?_ (ih hbs)
      refine ⟨?_, fun j => ?_⟩
      · change (((a.1 + b.1) % p : Nat) : ZMod p) = ((u.val + v.val : ℤ) : ZMod p)
        rw [ZMod.natCast_mod, Nat.cast_add, Int.cast_add, ha.1, hb.1]
      · dsimp
        rw [pAddMod_inner_eq, gAddMod_getD, ha.2 j, hb.2 j]
        change (u.grad j : ZMod p) + (v.grad j : ZMod p) = ((u.grad j + v.grad j : ℤ) : ZMod p)
        rw [Int.cast_add]

private lemma jetMulMod_rel (p : ℕ) [NeZero p] {a b : Nat × List Nat} {u v : JetFin45}
    (ha : JetModRel p a u) (hb : JetModRel p b v) :
    JetModRel p (jetMulMod p a b) (u * v) := by
  refine ⟨?_, fun j => ?_⟩
  · change (((a.1 * b.1) % p : Nat) : ZMod p) = ((u.val * v.val : ℤ) : ZMod p)
    rw [ZMod.natCast_mod, Nat.cast_mul, Int.cast_mul, ha.1, hb.1]
  · change ((gAddMod p (gScaleMod p b.1 a.2) (gScaleMod p a.1 b.2)).getD j.val 0 : ZMod p) =
      ((u.grad j * v.val + u.val * v.grad j : ℤ) : ZMod p)
    rw [gAddMod_getD, gScaleMod_getD, gScaleMod_getD, ha.1, hb.1, ha.2 j, hb.2 j]
    push_cast; ring

private lemma pScaleJetMod_rel (p : ℕ) [NeZero p] {c : Nat × List Nat} {w : JetFin45}
    (hc : JetModRel p c w) {xs : List (Nat × List Nat)} {us : List JetFin45}
    (h : List.Forall₂ (JetModRel p) xs us) :
    List.Forall₂ (JetModRel p) (pScaleJetMod p c xs) (Degree30.pscale w us) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (jetMulMod_rel p hc hx) ih

private lemma jetModRel_zero (p : ℕ) [NeZero p] : JetModRel p (0, []) (0 : JetFin45) :=
  ⟨by simp, fun _ => by simp [List.getD]⟩

private lemma jetModRel_one (p : ℕ) [NeZero p] : JetModRel p (1, []) (1 : JetFin45) :=
  ⟨by simp, fun _ => by simp [List.getD]⟩

private lemma pMulJetMod_rel (p : ℕ) [NeZero p] {xs ys : List (Nat × List Nat)} {us vs : List JetFin45}
    (h1 : List.Forall₂ (JetModRel p) xs us) (h2 : List.Forall₂ (JetModRel p) ys vs) :
    List.Forall₂ (JetModRel p) (pMulJetMod p xs ys) (Degree30.pmul us vs) := by
  induction h1 with
  | nil => exact .nil
  | cons hx _ ih =>
    exact pAddMod_rel p (pScaleJetMod_rel p hx h2) (.cons (jetModRel_zero p) ih)

private lemma jetParamMod_rel (p : ℕ) [NeZero p] (ws : List Nat) (k : ℕ) :
    JetModRel p (jetParamMod p ws k) (jetFinParam ws k) := by
  by_cases hk : k < 45
  · refine ⟨?_, fun j => ?_⟩
    · simp [jetParamMod, jetFinParam, hk, ZMod.natCast_mod]
    · simp only [jetParamMod, jetFinParam, hk, ↓reduceIte, jetUnitNat_getD]
      by_cases hj : j.val = k
      · have hfin : j = ⟨k, hk⟩ := Fin.ext hj
        simp [hfin]
      · have hfin : j ≠ ⟨k, hk⟩ := fun h => hj (congrArg Fin.val h)
        simp [hj, hfin]
  · simpa [jetParamMod, jetFinParam, hk] using jetModRel_zero p

private lemma combineJetMod_rel (p : ℕ) [NeZero p] (ws : List Nat)
    {u : List (List (Nat × List Nat))} {v : List (List JetFin45)}
    (huv : List.Forall₂ (List.Forall₂ (JetModRel p)) u v) (l : RawForm) :
    List.Forall₂ (JetModRel p) (combineJetMod p ws u l) (combine (jetFinParam ws) v l) := by
  induction l with
  | nil => exact .nil
  | cons x t ih =>
    obtain ⟨k, opt⟩ := x
    have hk := lookup_related (JetModRel p) huv k
    cases opt with
    | none => exact pAddMod_rel p hk ih
    | some i => exact pAddMod_rel p (pScaleJetMod_rel p (jetParamMod_rel p ws i) hk) ih

private lemma runJetMod_rel (p : ℕ) [NeZero p] (ws : List Nat) (out : RawForm) (t : RawWord)
    {u : List (List (Nat × List Nat))} {v : List (List JetFin45)}
    (huv : List.Forall₂ (List.Forall₂ (JetModRel p)) u v) :
    List.Forall₂ (JetModRel p) (runJetMod p ws out t u) (run (jetFinParam ws) out t v) := by
  induction t generalizing u v with
  | nil => exact combineJetMod_rel p ws huv out
  | cons g t ih =>
    obtain ⟨l, r⟩ := g
    exact ih (.cons (pMulJetMod_rel p (combineJetMod_rel p ws huv l) (combineJetMod_rel p ws huv r)) huv)

theorem evalWord41JetsMod_rel (p : ℕ) [NeZero p] (ws : List Nat) :
    List.Forall₂ (JetModRel p) (evalWord41JetsMod p ws) (coeffs word41Program (jetFinParam ws)) :=
  runJetMod_rel p ws rawOut41 rawWord41
    (.cons (.cons (jetModRel_zero p) (.cons (jetModRel_one p) .nil))
      (.cons (.cons (jetModRel_one p) .nil) .nil))

theorem evalWord41JetsMod_entry_rel (p : ℕ) [NeZero p] (ws : List Nat) (i : Fin 42) :
    JetModRel p ((evalWord41JetsMod p ws).getD i.val (0, []))
      (values word41Program (jetFinParam ws) i) :=
  forall2_getD (JetModRel p) (jetModRel_zero p) (evalWord41JetsMod_rel p ws) i.val

/-! ### 5. Soundness of the Four `42 × 42` Modular Rank Certificates (`127` & `257`) -/

def mat42OfNatList (R : Type*) [CommRing R] (M : List (List Nat)) : Matrix (Fin 42) (Fin 42) R :=
  fun i j => (((M.getD i.val []).getD j.val 0 : Nat) : R)

def mat42OfNatListT (R : Type*) [CommRing R] (MT : List (List Nat)) : Matrix (Fin 42) (Fin 42) R :=
  fun i j => (((MT.getD j.val []).getD i.val 0 : Nat) : R)

private lemma dotNat_eq_sum_fin42 {R : Type*} [CommRing R] {a b : List Nat}
    (ha : a.length = 42) (hb : b.length = 42) :
    ((dotNat a b : Nat) : R) = ∑ k : Fin 42, ((a.getD k.val 0 : Nat) : R) * ((b.getD k.val 0 : Nat) : R) := by
  unfold dotNat
  have hfold : ∀ (l : List Nat) (acc : Nat),
      ((l.foldl (· + ·) acc : Nat) : R) = (acc : R) + ((l.sum : Nat) : R) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih, List.sum_cons]
      push_cast; ring
  rw [hfold, Nat.cast_zero, zero_add]
  have hlen : (a.zipWith (· * ·) b).length = 42 := by simp [ha, hb]
  have hsum_range : ∀ (m : ℕ) (l : List Nat), l.length = m →
      ((l.sum : Nat) : R) = ∑ k : Fin m, ((l.getD k.val 0 : Nat) : R) := by
    intro m
    induction m with
    | zero =>
      intro l hl
      cases l with
      | nil => simp
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        rw [List.sum_cons, Nat.cast_add, ih xs hl, Fin.sum_univ_succ]
        simp [List.getD]
  rw [hsum_range 42 _ hlen]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_a : k.val < a.length := by rw [ha]; exact k.isLt
  have hk_b : k.val < b.length := by rw [hb]; exact k.isLt
  simp [List.getD, hk_a, hk_b, Nat.cast_mul]

private lemma row_lengths_42_of_checkTranspose {m mT : List (List Nat)}
    (h : checkTranspose m mT = true) :
    m.length = 42 ∧ mT.length = 42 ∧ (∀ i : Fin 42, (m.getD i.val []).length = 42) ∧
    mat42OfNatListT (ZMod 127) mT = mat42OfNatList (ZMod 127) m ∧
    mat42OfNatListT (ZMod 257) mT = mat42OfNatList (ZMod 257) m := by
  unfold checkTranspose at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hm, hmT⟩, hall⟩
  have hlen : ∀ i : Fin 42, (m.getD i.val []).length = 42 := fun i =>
    (hall i (List.mem_range.mpr i.isLt)).1
  have hentry : ∀ i j : Fin 42, (mT.getD j.val []).getD i.val 0 = (m.getD i.val []).getD j.val 0 :=
    fun i j => (hall i (List.mem_range.mpr i.isLt)).2 j (List.mem_range.mpr j.isLt)
  refine ⟨hm, hmT, hlen, ?_, ?_⟩
  · ext i j; dsimp [mat42OfNatListT, mat42OfNatList]; rw [hentry i j]
  · ext i j; dsimp [mat42OfNatListT, mat42OfNatList]; rw [hentry i j]

theorem checkMulIdMod_sound (p : ℕ) [NeZero p] {invA matBT : List (List Nat)}
    (hinv_rows : ∀ i : Fin 42, (invA.getD i.val []).length = 42)
    (hBT_cols : ∀ j : Fin 42, (matBT.getD j.val []).length = 42)
    (hok : checkMulIdMod p invA matBT = true) :
    mat42OfNatList (ZMod p) invA * mat42OfNatListT (ZMod p) matBT = 1 := by
  unfold checkMulIdMod at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  rcases hok with ⟨_, hall⟩
  ext i j
  have hij := (hall i (List.mem_range.mpr i.isLt)) j (List.mem_range.mpr j.isLt)
  rw [Matrix.mul_apply]
  have hdot := dotNat_eq_sum_fin42 (R := ZMod p) (hinv_rows i) (hBT_cols j)
  have hsum : (∑ k : Fin 42, mat42OfNatList (ZMod p) invA i k * mat42OfNatListT (ZMod p) matBT k j) =
      ((dotNat (invA.getD i.val []) (matBT.getD j.val []) : Nat) : ZMod p) := by
    rw [hdot]; rfl
  rw [hsum, ← ZMod.natCast_mod, hij]
  by_cases heq : i = j
  · subst heq; simp
  · have hval : i.val ≠ j.val := fun h => heq (Fin.ext h)
    have hbeq : (i.val == j.val) = false := beq_false_of_ne hval
    simp [heq, hval]

private theorem rows42_invC127 : (List.finRange 42).all (fun i : Fin 42 => (invCoeff127List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_invE127 : (List.finRange 42).all (fun i : Fin 42 => (invEval127List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_subCT127 : (List.finRange 42).all (fun i : Fin 42 => (subJacCT127List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_subET127 : (List.finRange 42).all (fun i : Fin 42 => (subJacET127List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_invC257 : (List.finRange 42).all (fun i : Fin 42 => (invCoeff257List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_invE257 : (List.finRange 42).all (fun i : Fin 42 => (invEval257List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_subCT257 : (List.finRange 42).all (fun i : Fin 42 => (subJacCT257List.getD i.val []).length == 42) = true := by decide +kernel
private theorem rows42_subET257 : (List.finRange 42).all (fun i : Fin 42 => (subJacET257List.getD i.val []).length == 42) = true := by decide +kernel

private lemma len42_of_all {m : List (List Nat)}
    (h : (List.finRange 42).all (fun i : Fin 42 => (m.getD i.val []).length == 42) = true) :
    ∀ i : Fin 42, (m.getD i.val []).length = 42 := by
  rw [List.all_eq_true] at h
  intro i
  exact eq_of_beq (h i (List.mem_finRange i))

/-- Full rank `42` of BOTH the coefficient Jacobian and evaluation Jacobian over BOTH `ZMod 127`
and `ZMod 257` (`REAL-SPECTRA-67.md` §1 & `real67_edges.py`). -/
theorem word41_mod127_and_mod257_full_ranks :
    mat42OfNatList (ZMod 127) invCoeff127List * mat42OfNatList (ZMod 127) subJacC127List = 1 ∧
    mat42OfNatList (ZMod 127) invEval127List * mat42OfNatListT (ZMod 127) subJacET127List = 1 ∧
    mat42OfNatList (ZMod 257) invCoeff257List * mat42OfNatList (ZMod 257) subJacC257List = 1 ∧
    mat42OfNatList (ZMod 257) invEval257List * mat42OfNatListT (ZMod 257) subJacET257List = 1 := by
  have hT127 := (row_lengths_42_of_checkTranspose subJacCT127_ok).2.2.2.1
  have hT257 := (row_lengths_42_of_checkTranspose subJacCT257_ok).2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hT127]
    exact checkMulIdMod_sound 127 (len42_of_all rows42_invC127) (len42_of_all rows42_subCT127) invC127_ok
  · exact checkMulIdMod_sound 127 (len42_of_all rows42_invE127) (len42_of_all rows42_subET127) invE127_ok
  · rw [← hT257]
    exact checkMulIdMod_sound 257 (len42_of_all rows42_invC257) (len42_of_all rows42_subCT257) invC257_ok
  · exact checkMulIdMod_sound 257 (len42_of_all rows42_invE257) (len42_of_all rows42_subET257) invE257_ok

/-! ### 6. Real Fréchet Rank 42, Open Image, `HasOpen 7 41`, and `NoIdentity 7 41` -/

def pivotColFin (c : Fin 42) : Fin 45 :=
  ⟨pivotCols42List.getD c.val 0, by
    have : (List.finRange 42).all (fun k : Fin 42 => decide (pivotCols42List.getD k.val 0 < 45)) = true := by
      decide +kernel
    rw [List.all_eq_true] at this
    exact of_decide_eq_true (this c (List.mem_finRange c))⟩

noncomputable def wStar127 : Fin 45 → ℝ := fun j => (ws127List.getD j.val 0 : ℝ)

noncomputable def embedSlice42 : (Fin 42 → ℝ) →L[ℝ] (Fin 45 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u j => ∑ c : Fin 42, if pivotColFin c = j then u c else 0
      map_add' := fun x y => by
        ext j
        change (∑ c : Fin 42, if pivotColFin c = j then x c + y c else 0) =
          (∑ c : Fin 42, if pivotColFin c = j then x c else 0) +
            (∑ c : Fin 42, if pivotColFin c = j then y c else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      map_smul' := fun r x => by
        ext j
        change (∑ c : Fin 42, if pivotColFin c = j then r * x c else 0) =
          r * (∑ c : Fin 42, if pivotColFin c = j then x c else 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring }

@[simp]
theorem embedSlice42_single (c : Fin 42) :
    embedSlice42 (Pi.single c (1 : ℝ)) = Pi.single (pivotColFin c) (1 : ℝ) := by
  ext j
  change (∑ c' : Fin 42, if pivotColFin c' = j then (Pi.single c (1 : ℝ) : Fin 42 → ℝ) c' else 0) =
    (Pi.single (pivotColFin c) (1 : ℝ) : Fin 45 → ℝ) j
  rw [Finset.sum_eq_single c]
  · by_cases h : pivotColFin c = j
    · subst h; simp
    · have hne : j ≠ pivotColFin c := fun hh => h hh.symm
      simp [h]
  · intro c' _ hne; simp [Pi.single_eq_of_ne hne]
  · intro habs; exact False.elim (habs (Finset.mem_univ c))

noncomputable def sliceMap41 (u : Fin 42 → ℝ) : Fin 42 → ℝ :=
  coeffMap41 (wStar127 + embedSlice42 u)

theorem embedSlice42_apply (u : Fin 42 → ℝ) (j : Fin 45) :
    embedSlice42 u j = ∑ c : Fin 42, if pivotColFin c = j then u c else 0 := rfl

theorem sliceMap41_eq (u : Fin 42 → ℝ) :
    sliceMap41 u = coeffMap41 (wStar127 + embedSlice42 u) := rfl

theorem jetFinRealRel_coeffMap41_wStar127 (i : Fin 42) :
    (∀ u : Fin 45 → ℝ, AnalyticAt ℝ (fun v => coeffMap41 v i) u) ∧
    coeffMap41 wStar127 i = ((values word41Program (jetFinParam ws127List) i).val : ℝ) ∧
    HasFDerivAt (fun v => coeffMap41 v i)
      (clmOfJetFin (values word41Program (jetFinParam ws127List) i).grad) wStar127 := by
  have h := jetFinRealRel_coeffMap41 ws127List i
  dsimp [JetFinRealRel] at h
  exact h

attribute [irreducible] poly41Real coeffMap41 wStar127 embedSlice42 sliceMap41

private lemma analyticAt_pi_fin42 {f : (Fin 42 → ℝ) → (Fin 42 → ℝ)} {u : Fin 42 → ℝ}
    (hf : ∀ i : Fin 42, AnalyticAt ℝ (fun v => f v i) u) :
    AnalyticAt ℝ f u := by
  have hsum : ∀ s : Finset (Fin 42),
      AnalyticAt ℝ (fun v : Fin 42 → ℝ =>
        ∑ i ∈ s, ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 42 => ℝ) i (f v i)) u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : Fin 42 → ℝ => (0 : Fin 42 → ℝ)) u)
    | @insert a s ha ih =>
      let sa : ℝ →L[ℝ] (Fin 42 → ℝ) := ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 42 => ℝ) a
      have h1 : AnalyticAt ℝ (sa ∘ fun v => f v a) u :=
        AnalyticAt.comp (sa.analyticAt (f u a)) (hf a)
      have h2 := h1.add ih
      have heq : (fun v : Fin 42 → ℝ =>
          ∑ i ∈ insert a s, ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 42 => ℝ) i (f v i)) =
          (fun v => sa (f v a) + ∑ i ∈ s, ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 42 => ℝ) i (f v i)) := by
        funext v; simp [Finset.sum_insert ha, sa]
      rwa [heq]
  have hf_eq : f = (fun v : Fin 42 → ℝ =>
      ∑ i ∈ Finset.univ, ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 42 => ℝ) i (f v i)) := by
    funext v; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf_eq]
  exact hsum Finset.univ

theorem sliceMap41_analyticAt (u : Fin 42 → ℝ) : AnalyticAt ℝ sliceMap41 u := by
  refine analyticAt_pi_fin42 fun i => ?_
  have haff : AnalyticAt ℝ (fun v : Fin 42 → ℝ => wStar127 + embedSlice42 v) u :=
    analyticAt_const.add (embedSlice42.analyticAt u)
  have hfun : (fun v : Fin 42 → ℝ => sliceMap41 v i) =
      ((fun w : Fin 45 → ℝ => coeffMap41 w i) ∘ fun v : Fin 42 → ℝ => wStar127 + embedSlice42 v) := by
    funext v; rw [Function.comp_apply, sliceMap41_eq]
  rw [hfun]
  exact AnalyticAt.comp ((jetFinRealRel_coeffMap41_wStar127 i).1 (wStar127 + embedSlice42 u)) haff

def subJacInt127 : Matrix (Fin 42) (Fin 42) ℤ :=
  fun row col => (values word41Program (jetFinParam ws127List) row).grad (pivotColFin col)

theorem subJacInt127_mod127_eq :
    subJacInt127.map (Int.castRingHom (ZMod 127)) = mat42OfNatList (ZMod 127) subJacC127List := by
  ext row col
  have hrel := (evalWord41JetsMod_entry_rel 127 ws127List row).2 (pivotColFin col)
  change ((values word41Program (jetFinParam ws127List) row).grad (pivotColFin col) : ZMod 127) =
    (((subJacC127List.getD row.val []).getD col.val 0 : Nat) : ZMod 127)
  rw [← hrel, ← subJacC127_eq]
  unfold computeSubJacCoeffMod
  have hlen_eval : (evalWord41JetsMod 127 ws127List).length = 42 := by
    have h1 := (evalWord41JetsMod_rel 127 ws127List).length_eq
    have h2 : (coeffs word41Program (jetFinParam ws127List)).length = 42 := by
      have h3 := (coeffs_rel (fun (_ : JetFin45) (_ : ℕ) => True) trivial trivial
        (fun {_ _ _ _} _ _ => trivial) (fun {_ _ _ _} _ _ => trivial)
        (jetFinParam ws127List) (fun _ => 0) (fun _ => trivial) word41Program).length_eq
      have h4 : (coeffs word41Program (fun _ => (0 : ℕ))).length = 42 := by decide +kernel
      exact h3.trans h4
    exact h1.trans h2
  have hlen_piv : pivotCols42List.length = 42 := by decide +kernel
  have hr : row.val < (evalWord41JetsMod 127 ws127List).length := by rw [hlen_eval]; exact row.isLt
  have hc : col.val < pivotCols42List.length := by rw [hlen_piv]; exact col.isLt
  simp [List.getD, hr, hc, pivotColFin]

theorem subJacInt127_apply (row col : Fin 42) :
    subJacInt127 row col = (values word41Program (jetFinParam ws127List) row).grad (pivotColFin col) := rfl

attribute [irreducible] subJacInt127

theorem subJacInt127_real_det_ne_zero :
    (subJacInt127.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have hmod := word41_mod127_and_mod257_full_ranks.1
  rw [← subJacInt127_mod127_eq] at hmod
  have hdet_mod : (mat42OfNatList (ZMod 127) invCoeff127List).det *
      (subJacInt127.map (Int.castRingHom (ZMod 127))).det = 1 := by
    rw [← Matrix.det_mul, hmod, Matrix.det_one]
  have hdetZ_ne : subJacInt127.det ≠ 0 := by
    intro h0
    have hmap_det : (subJacInt127.map (Int.castRingHom (ZMod 127))).det =
        (Int.castRingHom (ZMod 127)) subJacInt127.det :=
      (RingHom.map_det (Int.castRingHom (ZMod 127)) subJacInt127).symm
    rw [hmap_det, h0, map_zero, mul_zero] at hdet_mod
    exact (by decide : (0 : ZMod 127) ≠ 1) hdet_mod
  have hmap_real : (subJacInt127.map (Int.castRingHom ℝ)).det =
      (Int.castRingHom ℝ) subJacInt127.det :=
    (RingHom.map_det (Int.castRingHom ℝ) subJacInt127).symm
  rw [hmap_real]
  exact Int.cast_ne_zero.mpr hdetZ_ne

theorem sliceMap41_hasFDerivAt_zero :
    HasFDerivAt sliceMap41
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (subJacInt127.map (Int.castRingHom ℝ))))
      0 := by
  let Lmat : (Fin 42 → ℝ) →L[ℝ] (Fin 42 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (subJacInt127.map (Int.castRingHom ℝ)))
  have hcoord : ∀ row : Fin 42,
      HasFDerivAt (fun u : Fin 42 → ℝ => sliceMap41 u row)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 42 => ℝ) row).comp Lmat) 0 := by
    intro row
    have haff : HasFDerivAt (fun u : Fin 42 → ℝ => wStar127 + embedSlice42 u) embedSlice42 0 := by
      simpa using (hasFDerivAt_const wStar127 (0 : Fin 42 → ℝ)).add (embedSlice42.hasFDerivAt (x := 0))
    have hw0 : wStar127 + embedSlice42 0 = wStar127 := by rw [map_zero, add_zero]
    have hjet : HasFDerivAt (fun w => coeffMap41 w row)
        (clmOfJetFin (values word41Program (jetFinParam ws127List) row).grad) wStar127 :=
      (jetFinRealRel_coeffMap41_wStar127 row).2.2
    have hcomp : HasFDerivAt (fun u : Fin 42 → ℝ => sliceMap41 u row)
        ((clmOfJetFin (values word41Program (jetFinParam ws127List) row).grad).comp embedSlice42) 0 := by
      have hfun : (fun u : Fin 42 → ℝ => sliceMap41 u row) =
          ((fun w => coeffMap41 w row) ∘ fun u => wStar127 + embedSlice42 u) := by
        funext u; rw [Function.comp_apply, sliceMap41_eq]
      rw [hfun]
      refine HasFDerivAt.comp 0 ?_ haff
      rw [hw0]
      exact hjet
    have hlin_eq : ((clmOfJetFin (values word41Program (jetFinParam ws127List) row).grad).comp embedSlice42) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 42 => ℝ) row).comp Lmat := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, clmOfJetFin_apply, embedSlice42_apply,
        ContinuousLinearMap.proj_apply]
      change (∑ j : Fin 45, ((values word41Program (jetFinParam ws127List) row).grad j : ℝ) *
          (∑ c : Fin 42, if pivotColFin c = j then u c else 0)) =
        ∑ c : Fin 42, (subJacInt127.map (Int.castRingHom ℝ)) row c * u c
      have hcomm : (∑ j : Fin 45, ((values word41Program (jetFinParam ws127List) row).grad j : ℝ) *
          (∑ c : Fin 42, if pivotColFin c = j then u c else 0)) =
          ∑ c : Fin 42, ∑ j : Fin 45,
            if pivotColFin c = j then ((values word41Program (jetFinParam ws127List) row).grad j : ℝ) * u c else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (pivotColFin c)]
      · simp [subJacInt127_apply]
      · intro j _ hne; simp [hne.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    rwa [← hlin_eq]
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hL_eq : (ContinuousLinearMap.pi fun row : Fin 42 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 42 => ℝ) row).comp Lmat) = Lmat := by
    ext u row; rfl
  rwa [hL_eq] at hpi

theorem fderiv_sliceMap41_bijective :
    Function.Bijective (fderiv ℝ sliceMap41 0) := by
  rw [sliceMap41_hasFDerivAt_zero.fderiv]
  let JR := subJacInt127.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Matrix.toLin' JR) := by
    intro x y hxy
    have hsub : JR *ᵥ (x - y) = 0 := by
      change Matrix.toLin' JR (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero subJacInt127_real_det_ne_zero hsub)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Real Fréchet derivative of the 45-parameter degree-41 map `coeffMap41` at `wStar127` is
surjective onto `ℝ^42` (full real differential rank `42`). -/
theorem fderiv_coeffMap41_surjective :
    Function.Surjective (fderiv ℝ coeffMap41 wStar127) := by
  have haff : HasFDerivAt (fun u : Fin 42 → ℝ => wStar127 + embedSlice42 u) embedSlice42 0 := by
    simpa using (hasFDerivAt_const wStar127 (0 : Fin 42 → ℝ)).add (embedSlice42.hasFDerivAt (x := 0))
  have hcd : DifferentiableAt ℝ coeffMap41 wStar127 := by
    rw [differentiableAt_pi]
    intro i
    exact ((jetFinRealRel_coeffMap41_wStar127 i).1 wStar127).differentiableAt
  have hw0 : wStar127 + embedSlice42 0 = wStar127 := by rw [map_zero, add_zero]
  have hchain : HasFDerivAt sliceMap41 ((fderiv ℝ coeffMap41 wStar127).comp embedSlice42) 0 := by
    have hfun : sliceMap41 = (coeffMap41 ∘ fun u => wStar127 + embedSlice42 u) := by
      funext u; exact sliceMap41_eq u
    rw [hfun]
    refine HasFDerivAt.comp 0 ?_ haff
    rw [hw0]
    exact hcd.hasFDerivAt
  have hsurj_comp : Function.Surjective ((fderiv ℝ coeffMap41 wStar127).comp embedSlice42) := by
    rw [← hchain.fderiv]
    exact fderiv_sliceMap41_bijective.2
  intro y
  obtain ⟨u, hu⟩ := hsurj_comp y
  exact ⟨embedSlice42 u, hu⟩

/-- **Open Image at Degree 41 (`REAL-SPECTRA-67.md` §1, p. 119)**:
Seven products attain a nonempty real open subset of exact degree-41 polynomials (`HasOpen 7 41`).
No claim of global density at degree 41 is made. -/
theorem hasOpen_seven_41 : HasOpen 7 41 := by
  let L := fderiv ℝ sliceMap41 0
  let eqv : (Fin 42 → ℝ) ≃L[ℝ] (Fin 42 → ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap fderiv_sliceMap41_bijective).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt sliceMap41 (eqv : (Fin 42 → ℝ) →L[ℝ] (Fin 42 → ℝ)) 0 := by
    have heqv_eq : (eqv : (Fin 42 → ℝ) →L[ℝ] (Fin 42 → ℝ)) = fderiv ℝ sliceMap41 0 := by
      ext v; rfl
    rw [heqv_eq]
    exact (sliceMap41_analyticAt 0).hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph sliceMap41
  have h0_src : (0 : Fin 42 → ℝ) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have he_coe : (e : (Fin 42 → ℝ) → (Fin 42 → ℝ)) = sliceMap41 := hstrict.toOpenPartialHomeomorph_coe
  let y0 : Fin 42 → ℝ := sliceMap41 0
  have hy0_tgt : y0 ∈ e.target := by
    have : e 0 = y0 := by rw [he_coe]
    rw [← this]
    exact e.map_source h0_src
  have hy0_lead : y0 (Fin.last 41) ≠ 0 := by
    have h1 : coeffMap41 wStar127 (Fin.last 41) =
        ((values word41Program (jetFinParam ws127List) (Fin.last 41)).val : ℝ) :=
      (jetFinRealRel_coeffMap41_wStar127 (Fin.last 41)).2.1
    have hmod_val := (evalWord41JetsMod_entry_rel 127 ws127List (Fin.last 41)).1
    have hw0 : wStar127 + embedSlice42 0 = wStar127 := by rw [map_zero, add_zero]
    have hy0_eq : y0 (Fin.last 41) = coeffMap41 wStar127 (Fin.last 41) := by
      dsimp [y0]; rw [sliceMap41_eq, hw0]
    rw [hy0_eq, h1]
    intro h0R
    have h0Z : (values word41Program (jetFinParam ws127List) (Fin.last 41)).val = 0 :=
      Int.cast_eq_zero.mp h0R
    change (((evalWord41JetsMod 127 ws127List).getD 41 (0, [])).1 : ZMod 127) = _ at hmod_val
    rw [lead127_mod_ok, h0Z, Int.cast_zero] at hmod_val
    exact (by decide : ((61 : Nat) : ZMod 127) ≠ 0) hmod_val
  let U : Set (Fin 42 → ℝ) := e.target ∩ {v : Fin 42 → ℝ | v (Fin.last 41) ≠ 0}
  have hU_open : IsOpen U :=
    e.open_target.inter (isOpen_ne_fun (continuous_apply (Fin.last 41)) continuous_const)
  have hU_ne : U.Nonempty := ⟨y0, hy0_tgt, hy0_lead⟩
  have hU_sub : U ⊆ exactOutputs 7 41 := by
    intro v ⟨hvt, hv_lead⟩
    let u := e.symm v
    have hfu : sliceMap41 u = v := by
      rw [← he_coe]
      exact e.right_inv hvt
    let w := wStar127 + embedSlice42 u
    let p := poly41Real w
    have hp_coeff : ∀ i : Fin 42, p.coeff i.val = v i := by
      intro i
      rw [poly41Real_coeff, ← hfu, sliceMap41_eq]
    have hp_deg : p.natDegree = 41 := by
      refine le_antisymm (poly41Real_natDegree_le w) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      have hlast : p.coeff 41 = v (Fin.last 41) := hp_coeff (Fin.last 41)
      rw [hlast]
      exact hv_lead
    exact ⟨hv_lead, p, 7, le_rfl, poly41Real_computes w, hp_deg, fun i => (hp_coeff i).symm⟩
  exact hU_ne.mono (interior_maximal hU_sub hU_open)

theorem noIdentity_seven_41 : NoIdentity 7 41 :=
  hasOpen_seven_41.noIdentity

end Ch6Upper.SevenEdges
