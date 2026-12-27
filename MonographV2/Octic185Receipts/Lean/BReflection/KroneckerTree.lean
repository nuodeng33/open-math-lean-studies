module

public import BReflection.KroneckerSoundness
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Binary block-tree Kronecker evaluator (`BlockTree`) reducing GMP big-integer
allocation from `O(N · L)` to `O(log N · L)` on multi-thousand-term polynomials,
with call-by-value `checkComb2FromVals` (preventing kernel `let` beta-duplication),
univariate/bivariate projection bridges (`evalRadixFlat_uni`, `encodeBivAux`),
and `dotEvalKron_eq` for modular Hermite last-column verification. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Kronecker
open Polynomial
open scoped BigOperators

/-! ### 1. Binary Block-Tree Representation & Soundness -/

inductive BlockTree where
  | leaf (k0 : ℕ) (L : List (ℕ × ℕ))
  | node (l r : BlockTree)

def shiftList (k0 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (dk, c) :: rest => (k0 + dk, c) :: shiftList k0 rest

noncomputable def toUniTree : BlockTree → Polynomial ℕ
  | .leaf k0 L => toUniFlat (shiftList k0 L)
  | .node l r => toUniTree l + toUniTree r

lemma monomial_mul_toUniFlat (k0 : ℕ) (L : List (ℕ × ℕ)) :
    Polynomial.monomial k0 1 * toUniFlat L = toUniFlat (shiftList k0 L) := by
  induction L with
  | nil => simp [toUniFlat, shiftList]
  | cons hd tl ih =>
    rcases hd with ⟨dk, c⟩
    simp only [toUniFlat, shiftList, mul_add, Polynomial.monomial_mul_monomial, one_mul, ih]

def sortedTree : BlockTree → Bool
  | .leaf _ L => sortedFrom 0 L
  | .node l r => sortedTree l && sortedTree r

def evalOneTree : BlockTree → ℕ
  | .leaf _ L => evalOneFlat L 0
  | .node l r => Nat.add (evalOneTree l) (evalOneTree r)

lemma evalOneTree_eq (T : BlockTree) :
    evalOneTree T = (toUniTree T).eval 1 := by
  induction T with
  | leaf k0 L =>
    rw [evalOneTree, evalOneFlat_zero, toUniTree, ← monomial_mul_toUniFlat]
    simp
  | node l r ihl ihr =>
    simp only [evalOneTree, toUniTree, Polynomial.eval_add, ← ihl, ← ihr]
    rfl

def evalBlockTree (B : ℕ) : BlockTree → ℕ
  | .leaf k0 L => Nat.mul (Nat.pow B k0) (evalKron B L)
  | .node l r => Nat.add (evalBlockTree B l) (evalBlockTree B r)

lemma evalBlockTree_eq (B : ℕ) (T : BlockTree) (hs : sortedTree T = true) :
    evalBlockTree B T = (toUniTree T).eval B := by
  induction T with
  | leaf k0 L =>
    simp only [sortedTree] at hs
    rw [evalBlockTree, evalKron_eq B L hs, toUniTree, ← monomial_mul_toUniFlat]
    change B ^ k0 * (toUniFlat L).eval B = (Polynomial.monomial k0 1 * toUniFlat L).eval B
    simp
  | node l r ihl ihr =>
    simp only [sortedTree, Bool.and_eq_true] at hs
    rw [evalBlockTree, ihl hs.1, ihr hs.2, toUniTree, Polynomial.eval_add]
    rfl

def validRadixTree (m D : ℕ) (degBnd : List ℕ) : BlockTree → Bool
  | .leaf k0 L => validRadixKeys m D degBnd (shiftList k0 L)
  | .node l r => validRadixTree m D degBnd l && validRadixTree m D degBnd r

def evalRadixTree {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R) : BlockTree → R
  | .leaf k0 L => evalRadixFlat m D x (shiftList k0 L)
  | .node l r => evalRadixTree m D x l + evalRadixTree m D x r

lemma psiRadix_toUniTree {R : Type*} [CommSemiring R] (m D : ℕ) (x : Fin m → R)
    (T : BlockTree) :
    psiRadix m D x (toUniTree T) = evalRadixTree m D x T := by
  induction T with
  | leaf k0 L =>
    simp [toUniTree, evalRadixTree, psiRadix_toUniFlat]
  | node l r ihl ihr =>
    simp [toUniTree, evalRadixTree, psiRadix_add, ihl, ihr]

lemma psiRadix_mul_toUniTree {R : Type*} [CommSemiring R] {m D : ℕ} (hD : 0 < D)
    (x : Fin m → R) {b₁ b₂ : List ℕ}
    (hb : ∀ j < m, b₁.getD j 0 + b₂.getD j 0 < D)
    (T₁ T₂ : BlockTree)
    (hv₁ : validRadixTree m D b₁ T₁ = true) (hv₂ : validRadixTree m D b₂ T₂ = true) :
    psiRadix m D x (toUniTree T₁ * toUniTree T₂) =
      evalRadixTree m D x T₁ * evalRadixTree m D x T₂ := by
  induction T₁ with
  | leaf k₁ L₁ =>
    simp only [validRadixTree] at hv₁
    induction T₂ with
    | leaf k₂ L₂ =>
      simp only [validRadixTree] at hv₂
      exact psiRadix_mul_toUniFlat hD x hb (shiftList k₁ L₁) (shiftList k₂ L₂) hv₁ hv₂
    | node l₂ r₂ ihl₂ ihr₂ =>
      simp only [validRadixTree, Bool.and_eq_true] at hv₂
      simp only [toUniTree, evalRadixTree] at ihl₂ ihr₂
      simp only [toUniTree, mul_add, psiRadix_add, evalRadixTree]
      rw [ihl₂ hv₂.1, ihr₂ hv₂.2]
  | node l₁ r₁ ihl₁ ihr₁ =>
    simp only [validRadixTree, Bool.and_eq_true] at hv₁
    rw [show toUniTree (.node l₁ r₁) = toUniTree l₁ + toUniTree r₁ from rfl,
      show evalRadixTree m D x (.node l₁ r₁) = evalRadixTree m D x l₁ + evalRadixTree m D x r₁ from rfl,
      add_mul, psiRadix_add, ihl₁ hv₁.1, ihr₁ hv₁.2, add_mul]

/-! ### 2. Signed 2-Generator Cofactor Certificate (`U * P₁ + W * P₂ = G * R`) -/

def degSumLt (m D : ℕ) (b₁ b₂ : List ℕ) : Bool :=
  (List.range m).all fun j => decide (b₁.getD j 0 + b₂.getD j 0 < D)

lemma degSumLt_sound {m D : ℕ} {b₁ b₂ : List ℕ} (h : degSumLt m D b₁ b₂ = true) :
    ∀ j < m, b₁.getD j 0 + b₂.getD j 0 < D := by
  intro j hj
  unfold degSumLt at h
  rw [List.all_eq_true] at h
  simpa using h j (List.mem_range.mpr hj)

/-- Call-by-value helpers so Lean's kernel evaluates each `evalOneTree` and `evalBlockTree`
argument once in WHNF before passing to `Nat.mul`, avoiding `let` beta-duplication. -/
def checkComb2Bounds1 (B oUp oUn oP₁p oP₁n oWp oWn oP₂p oP₂n oGp oGn oRp oRn : ℕ) : Bool :=
  Nat.ble (oUp * oP₁p + oUn * oP₁n + oWp * oP₂p + oWn * oP₂n + oGp * oRn + oGn * oRp + 1) B &&
  Nat.ble (oUp * oP₁n + oUn * oP₁p + oWp * oP₂n + oWn * oP₂p + oGp * oRp + oGn * oRn + 1) B

def checkComb2ValsB (vUp vUn vP₁p vP₁n vWp vWn vP₂p vP₂n vGp vGn vRp vRn : ℕ) : Bool :=
  Nat.beq
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul vUp vP₁p) (Nat.mul vUn vP₁n)) (Nat.mul vWp vP₂p)) (Nat.mul vWn vP₂n))
      (Nat.mul vGp vRn)) (Nat.mul vGn vRp))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul vUp vP₁n) (Nat.mul vUn vP₁p)) (Nat.mul vWp vP₂n)) (Nat.mul vWn vP₂p))
      (Nat.mul vGp vRp)) (Nat.mul vGn vRn))

def checkComb2Tree (B m D : ℕ) (bU bP₁ bW bP₂ bG bR : List ℕ)
    (Up Un P₁p P₁n Wp Wn P₂p P₂n Gp Gn Rp Rn : BlockTree) : Bool :=
  decide (0 < D) &&
  degSumLt m D bU bP₁ && degSumLt m D bW bP₂ && degSumLt m D bG bR &&
  sortedTree Up && sortedTree Un && sortedTree P₁p && sortedTree P₁n &&
  sortedTree Wp && sortedTree Wn && sortedTree P₂p && sortedTree P₂n &&
  sortedTree Gp && sortedTree Gn && sortedTree Rp && sortedTree Rn &&
  validRadixTree m D bU Up && validRadixTree m D bU Un &&
  validRadixTree m D bP₁ P₁p && validRadixTree m D bP₁ P₁n &&
  validRadixTree m D bW Wp && validRadixTree m D bW Wn &&
  validRadixTree m D bP₂ P₂p && validRadixTree m D bP₂ P₂n &&
  validRadixTree m D bG Gp && validRadixTree m D bG Gn &&
  validRadixTree m D bR Rp && validRadixTree m D bR Rn &&
  checkComb2Bounds1 B
    (evalOneTree Up) (evalOneTree Un) (evalOneTree P₁p) (evalOneTree P₁n)
    (evalOneTree Wp) (evalOneTree Wn) (evalOneTree P₂p) (evalOneTree P₂n)
    (evalOneTree Gp) (evalOneTree Gn) (evalOneTree Rp) (evalOneTree Rn) &&
  checkComb2ValsB
    (evalBlockTree B Up) (evalBlockTree B Un) (evalBlockTree B P₁p) (evalBlockTree B P₁n)
    (evalBlockTree B Wp) (evalBlockTree B Wn) (evalBlockTree B P₂p) (evalBlockTree B P₂n)
    (evalBlockTree B Gp) (evalBlockTree B Gn) (evalBlockTree B Rp) (evalBlockTree B Rn)

theorem comb2_tree_identity {R : Type*} [CommRing R] {B m D : ℕ}
    {bU bP₁ bW bP₂ bG bR : List ℕ}
    {Up Un P₁p P₁n Wp Wn P₂p P₂n Gp Gn Rp Rn : BlockTree}
    (x : Fin m → R)
    (hcert : checkComb2Tree B m D bU bP₁ bW bP₂ bG bR
      Up Un P₁p P₁n Wp Wn P₂p P₂n Gp Gn Rp Rn = true) :
    (evalRadixTree m D x Up - evalRadixTree m D x Un) *
      (evalRadixTree m D x P₁p - evalRadixTree m D x P₁n) +
    (evalRadixTree m D x Wp - evalRadixTree m D x Wn) *
      (evalRadixTree m D x P₂p - evalRadixTree m D x P₂n) =
    (evalRadixTree m D x Gp - evalRadixTree m D x Gn) *
      (evalRadixTree m D x Rp - evalRadixTree m D x Rn) := by
  dsimp only [checkComb2Tree, checkComb2Bounds1, checkComb2ValsB] at hcert
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at hcert
  obtain ⟨hD, hd1, hd2, hd3,
    hsUp, hsUn, hsP₁p, hsP₁n, hsWp, hsWn, hsP₂p, hsP₂n, hsGp, hsGn, hsRp, hsRn,
    hvUp, hvUn, hvP₁p, hvP₁n, hvWp, hvWn, hvP₂p, hvP₂n, hvGp, hvGn, hvRp, hvRn,
    hl1, hr1, hBeq⟩ := hcert
  let P_lhs : Polynomial ℕ :=
    toUniTree Up * toUniTree P₁p + toUniTree Un * toUniTree P₁n +
    toUniTree Wp * toUniTree P₂p + toUniTree Wn * toUniTree P₂n +
    toUniTree Gp * toUniTree Rn + toUniTree Gn * toUniTree Rp
  let P_rhs : Polynomial ℕ :=
    toUniTree Up * toUniTree P₁n + toUniTree Un * toUniTree P₁p +
    toUniTree Wp * toUniTree P₂n + toUniTree Wn * toUniTree P₂p +
    toUniTree Gp * toUniTree Rp + toUniTree Gn * toUniTree Rn
  have hP_lhs_1 : P_lhs.eval 1 < B := by
    dsimp only [P_lhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, ← evalOneTree_eq]
    exact Nat.lt_of_succ_le hl1
  have hP_rhs_1 : P_rhs.eval 1 < B := by
    dsimp only [P_rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, ← evalOneTree_eq]
    exact Nat.lt_of_succ_le hr1
  have hP_eval_B : P_lhs.eval B = P_rhs.eval B := by
    dsimp only [P_lhs, P_rhs]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    rw [← evalBlockTree_eq B Up hsUp, ← evalBlockTree_eq B Un hsUn,
      ← evalBlockTree_eq B P₁p hsP₁p, ← evalBlockTree_eq B P₁n hsP₁n,
      ← evalBlockTree_eq B Wp hsWp, ← evalBlockTree_eq B Wn hsWn,
      ← evalBlockTree_eq B P₂p hsP₂p, ← evalBlockTree_eq B P₂n hsP₂n,
      ← evalBlockTree_eq B Gp hsGp, ← evalBlockTree_eq B Gn hsGn,
      ← evalBlockTree_eq B Rp hsRp, ← evalBlockTree_eq B Rn hsRn]
    exact hBeq
  have hpoly_eq : P_lhs = P_rhs := poly_nat_eq_of_eval_eq hP_lhs_1 hP_rhs_1 hP_eval_B
  have hpsi := congrArg (psiRadix m D x) hpoly_eq
  dsimp only [P_lhs, P_rhs] at hpsi
  have hb1 := degSumLt_sound hd1
  have hb2 := degSumLt_sound hd2
  have hb3 := degSumLt_sound hd3
  simp only [psiRadix_add] at hpsi
  rw [psiRadix_mul_toUniTree hD x hb1 Up P₁p hvUp hvP₁p,
    psiRadix_mul_toUniTree hD x hb1 Un P₁n hvUn hvP₁n,
    psiRadix_mul_toUniTree hD x hb2 Wp P₂p hvWp hvP₂p,
    psiRadix_mul_toUniTree hD x hb2 Wn P₂n hvWn hvP₂n,
    psiRadix_mul_toUniTree hD x hb3 Gp Rn hvGp hvRn,
    psiRadix_mul_toUniTree hD x hb3 Gn Rp hvGn hvRp,
    psiRadix_mul_toUniTree hD x hb1 Up P₁n hvUp hvP₁n,
    psiRadix_mul_toUniTree hD x hb1 Un P₁p hvUn hvP₁p,
    psiRadix_mul_toUniTree hD x hb2 Wp P₂n hvWp hvP₂n,
    psiRadix_mul_toUniTree hD x hb2 Wn P₂p hvWn hvP₂p,
    psiRadix_mul_toUniTree hD x hb3 Gp Rp hvGp hvRp,
    psiRadix_mul_toUniTree hD x hb3 Gn Rn hvGn hvRn] at hpsi
  linear_combination hpsi

/-! ### 3. Univariate & Bivariate Projection Bridges -/

def degLtFlat (D : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (e, _) :: rest => Nat.ble (e + 1) D && degLtFlat D rest

lemma shiftList_zero (L : List (ℕ × ℕ)) : shiftList 0 L = L := by
  induction L with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, c⟩; simp [shiftList, ih]

lemma evalRadixTree_uni2 {R : Type*} [CommSemiring R] {D : ℕ}
    (x₀ x₁ : R) (L : List (ℕ × ℕ)) (hd : degLtFlat D L = true) :
    evalRadixTree 2 D ![x₀, x₁] (.leaf 0 L) =
      ((toUniFlat L).map (Nat.castRingHom R)).eval x₀ := by
  rw [evalRadixTree, shiftList_zero]
  induction L with
  | nil => simp [evalRadixFlat, toUniFlat]
  | cons hd_el tl ih =>
    rcases hd_el with ⟨e, c⟩
    simp only [degLtFlat, Bool.and_eq_true, Nat.ble_eq] at hd
    have he : e < D := Nat.lt_of_succ_le hd.1
    simp only [evalRadixFlat, toUniFlat, Polynomial.map_add, Polynomial.map_monomial,
      Nat.coe_castRingHom, Polynomial.eval_add, Polynomial.eval_monomial, ih hd.2]
    congr 1
    rw [Fin.prod_univ_two]
    have h0 : (e / 1) % D = e := by rw [Nat.div_one, Nat.mod_eq_of_lt he]
    have h1 : (e / D ^ 1) % D = 0 := by rw [pow_one, Nat.div_eq_of_lt he, Nat.zero_mod]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, h0, h1, mul_one]


lemma evalRadixTree_uni3 {R : Type*} [CommSemiring R] {D : ℕ}
    (x₀ x₁ x₂ : R) (L : List (ℕ × ℕ)) (hd : degLtFlat D L = true) :
    evalRadixTree 3 D ![x₀, x₁, x₂] (.leaf 0 L) =
      ((toUniFlat L).map (Nat.castRingHom R)).eval x₀ := by
  rw [evalRadixTree, shiftList_zero]
  induction L with
  | nil => simp [evalRadixFlat, toUniFlat]
  | cons hd_el tl ih =>
    rcases hd_el with ⟨e, c⟩
    simp only [degLtFlat, Bool.and_eq_true, Nat.ble_eq] at hd
    have he : e < D := Nat.lt_of_succ_le hd.1
    have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le e) he
    have he2 : e < D ^ 2 := lt_of_lt_of_le he (by rw [sq]; exact Nat.le_mul_of_pos_right D hD0)
    simp only [evalRadixFlat, toUniFlat, Polynomial.map_add, Polynomial.map_monomial,
      Nat.coe_castRingHom, Polynomial.eval_add, Polynomial.eval_monomial, ih hd.2]
    congr 1
    rw [Fin.prod_univ_three]
    have h0 : (e / 1) % D = e := by rw [Nat.div_one, Nat.mod_eq_of_lt he]
    have h1 : (e / D ^ 1) % D = 0 := by rw [pow_one, Nat.div_eq_of_lt he, Nat.zero_mod]
    have h2 : (e / D ^ 2) % D = 0 := by rw [Nat.div_eq_of_lt he2, Nat.zero_mod]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, h0, h1, h2, mul_one]

lemma evalRadixFlat_drop4to3 {R : Type*} [CommSemiring R] {D b₀ b₁ b₂ : ℕ}
    (x₀ x₁ x₂ x₃ : R) (L : List (ℕ × ℕ))
    (hv : validRadixKeys 4 D [b₀, b₁, b₂, 0] L = true) :
    evalRadixFlat 4 D ![x₀, x₁, x₂, x₃] L = evalRadixFlat 3 D ![x₀, x₁, x₂] L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    have hv_tl : validRadixKeys 4 D [b₀, b₁, b₂, 0] tl = true := by
      simp only [validRadixKeys, Bool.and_eq_true] at hv; exact hv.2
    have hd3 := validRadixKeys_digit hv ⟨3, by decide⟩
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.le_zero] at hd3
    simp only [evalRadixFlat, ih hv_tl]
    congr 2
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hd3, pow_zero, mul_one]
    apply Finset.prod_congr rfl
    intro r _
    fin_cases r <;> rfl

lemma evalRadixTree_drop4to3 {R : Type*} [CommSemiring R] {D b₀ b₁ b₂ : ℕ}
    (x₀ x₁ x₂ x₃ : R) (T : BlockTree)
    (hv : validRadixTree 4 D [b₀, b₁, b₂, 0] T = true) :
    evalRadixTree 4 D ![x₀, x₁, x₂, x₃] T = evalRadixTree 3 D ![x₀, x₁, x₂] T := by
  induction T with
  | leaf k0 L =>
    simp only [validRadixTree] at hv
    exact evalRadixFlat_drop4to3 x₀ x₁ x₂ x₃ (shiftList k0 L) hv
  | node l r ihl ihr =>
    simp only [validRadixTree, Bool.and_eq_true] at hv
    simp only [evalRadixTree, ihl hv.1, ihr hv.2]


lemma evalRadixFlat_drop5to4 {R : Type*} [CommSemiring R] {D b₀ b₁ b₂ b₃ : ℕ}
    (x₀ x₁ x₂ x₃ x₄ : R) (L : List (ℕ × ℕ))
    (hv : validRadixKeys 5 D [b₀, b₁, b₂, b₃, 0] L = true) :
    evalRadixFlat 5 D ![x₀, x₁, x₂, x₃, x₄] L = evalRadixFlat 4 D ![x₀, x₁, x₂, x₃] L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    have hv_tl : validRadixKeys 5 D [b₀, b₁, b₂, b₃, 0] tl = true := by
      simp only [validRadixKeys, Bool.and_eq_true] at hv; exact hv.2
    have hd4 := validRadixKeys_digit hv ⟨4, by decide⟩
    simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.le_zero] at hd4
    simp only [evalRadixFlat, ih hv_tl]
    congr 2
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hd4, pow_zero, mul_one]
    apply Finset.prod_congr rfl
    intro r _
    fin_cases r <;> rfl

lemma evalRadixTree_drop5to4 {R : Type*} [CommSemiring R] {D b₀ b₁ b₂ b₃ : ℕ}
    (x₀ x₁ x₂ x₃ x₄ : R) (T : BlockTree)
    (hv : validRadixTree 5 D [b₀, b₁, b₂, b₃, 0] T = true) :
    evalRadixTree 5 D ![x₀, x₁, x₂, x₃, x₄] T = evalRadixTree 4 D ![x₀, x₁, x₂, x₃] T := by
  induction T with
  | leaf k0 L =>
    simp only [validRadixTree] at hv
    exact evalRadixFlat_drop5to4 x₀ x₁ x₂ x₃ x₄ (shiftList k0 L) hv
  | node l r ihl ihr =>
    simp only [validRadixTree, Bool.and_eq_true] at hv
    simp only [evalRadixTree, ihl hv.1, ihr hv.2]

def rekeyKey4 (D₁ D₂ k : ℕ) : ℕ :=
  (k % D₁) + D₂ * (((k / D₁) % D₁) + D₂ * (((k / D₁ ^ 2) % D₁) + D₂ * ((k / D₁ ^ 3) % D₁)))

def rekeyFlat4 (D₁ D₂ : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (k, c) :: rest => (rekeyKey4 D₁ D₂ k, c) :: rekeyFlat4 D₁ D₂ rest

def rekeyTree4 (D₁ D₂ : ℕ) : BlockTree → BlockTree
  | .leaf k0 L => .leaf 0 (rekeyFlat4 D₁ D₂ (shiftList k0 L))
  | .node l r => .node (rekeyTree4 D₁ D₂ l) (rekeyTree4 D₁ D₂ r)

lemma rekeyKey4_digits {D₁ D₂ : ℕ} (h1 : 0 < D₁) (hle : D₁ ≤ D₂) (k : ℕ) :
    let k' := rekeyKey4 D₁ D₂ k
    k' % D₂ = k % D₁ ∧
    (k' / D₂) % D₂ = (k / D₁) % D₁ ∧
    (k' / D₂ ^ 2) % D₂ = (k / D₁ ^ 2) % D₁ ∧
    (k' / D₂ ^ 3) % D₂ = (k / D₁ ^ 3) % D₁ := by
  have h2 : 0 < D₂ := lt_of_lt_of_le h1 hle
  let d0 := k % D₁
  let d1 := (k / D₁) % D₁
  let d2 := (k / D₁ ^ 2) % D₁
  let d3 := (k / D₁ ^ 3) % D₁
  have hd0 : d0 < D₂ := lt_of_lt_of_le (Nat.mod_lt _ h1) hle
  have hd1 : d1 < D₂ := lt_of_lt_of_le (Nat.mod_lt _ h1) hle
  have hd2 : d2 < D₂ := lt_of_lt_of_le (Nat.mod_lt _ h1) hle
  have hd3 : d3 < D₂ := lt_of_lt_of_le (Nat.mod_lt _ h1) hle
  dsimp only
  have hk' : rekeyKey4 D₁ D₂ k = d0 + D₂ * (d1 + D₂ * (d2 + D₂ * d3)) := rfl
  have hq1 : (d0 + D₂ * (d1 + D₂ * (d2 + D₂ * d3))) / D₂ = d1 + D₂ * (d2 + D₂ * d3) := by
    rw [mul_comm D₂, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hd0, zero_add]
  have hq2 : (d1 + D₂ * (d2 + D₂ * d3)) / D₂ = d2 + D₂ * d3 := by
    rw [mul_comm D₂, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hd1, zero_add]
  have hq3 : (d2 + D₂ * d3) / D₂ = d3 := by
    rw [mul_comm D₂, Nat.add_mul_div_right _ _ h2, Nat.div_eq_of_lt hd2, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk', mul_comm D₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd0]
  · rw [hk', hq1, mul_comm D₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd1]
  · rw [hk', sq, ← Nat.div_div_eq_div_mul, hq1, hq2, mul_comm D₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd2]
  · rw [hk', show D₂ ^ 3 = D₂ * D₂ * D₂ by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hq1, hq2, hq3, Nat.mod_eq_of_lt hd3]

lemma evalRadixTree_rekey4 {R : Type*} [CommSemiring R] {D₁ D₂ : ℕ}
    (h1 : 0 < D₁) (hle : D₁ ≤ D₂) (x : Fin 4 → R) (T : BlockTree) :
    evalRadixTree 4 D₂ x (rekeyTree4 D₁ D₂ T) = evalRadixTree 4 D₁ x T := by
  induction T with
  | node l r ihl ihr => simp only [rekeyTree4, evalRadixTree, ihl, ihr]
  | leaf k0 L =>
    simp only [rekeyTree4, evalRadixTree, shiftList_zero]
    induction (shiftList k0 L) with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k, c⟩
      simp only [rekeyFlat4, evalRadixFlat, ih]
      congr 2
      obtain ⟨e0, e1, e2, e3⟩ := rekeyKey4_digits h1 hle k
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, Nat.div_one, pow_one,
        show (3 : Fin 4).val = 3 from rfl, e0, e1, e2, e3]

def checkSameTree (B : ℕ) (T₁ T₂ : BlockTree) : Bool :=
  sortedTree T₁ && sortedTree T₂ &&
  Nat.ble (evalOneTree T₁ + 1) B && Nat.ble (evalOneTree T₂ + 1) B &&
  Nat.beq (evalBlockTree B T₁) (evalBlockTree B T₂)

lemma evalRadixTree_eq_of_checkSameTree {R : Type*} [CommSemiring R] {B m D : ℕ}
    {T₁ T₂ : BlockTree} (x : Fin m → R) (hc : checkSameTree B T₁ T₂ = true) :
    evalRadixTree m D x T₁ = evalRadixTree m D x T₂ := by
  dsimp only [checkSameTree] at hc
  simp only [Bool.and_eq_true, and_assoc, Nat.ble_eq, Nat.beq_eq] at hc
  obtain ⟨hs1, hs2, hb1, hb2, heq⟩ := hc
  have hp : toUniTree T₁ = toUniTree T₂ := by
    apply poly_nat_eq_of_eval_eq (B := B)
    · rw [← evalOneTree_eq]; exact Nat.lt_of_succ_le hb1
    · rw [← evalOneTree_eq]; exact Nat.lt_of_succ_le hb2
    · rw [← evalBlockTree_eq B T₁ hs1, ← evalBlockTree_eq B T₂ hs2]; exact heq
  rw [← psiRadix_toUniTree, ← psiRadix_toUniTree, hp]

def evalMonom5 {R : Type*} [CommSemiring R] (x₀ x₁ x₂ x₃ x₄ : R) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → R
  | [] => 0
  | (e₀, e₁, e₂, e₃, e₄, c) :: rest =>
    (c : R) * x₀ ^ e₀ * x₁ ^ e₁ * x₂ ^ e₂ * x₃ ^ e₃ * x₄ ^ e₄ + evalMonom5 x₀ x₁ x₂ x₃ x₄ rest

def monom5ToFlat (D : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (e₀, e₁, e₂, e₃, e₄, c) :: rest =>
    (e₀ + D * (e₁ + D * (e₂ + D * (e₃ + D * e₄))), c) :: monom5ToFlat D rest

def validMonom5 (D : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (e₀, e₁, e₂, e₃, e₄, _) :: rest =>
    decide (e₀ < D ∧ e₁ < D ∧ e₂ < D ∧ e₃ < D ∧ e₄ < D) && validMonom5 D rest

lemma evalRadixFlat_monom5 {R : Type*} [CommSemiring R] {D : ℕ}
    (x₀ x₁ x₂ x₃ x₄ : R) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hv : validMonom5 D L = true) :
    evalRadixFlat 5 D ![x₀, x₁, x₂, x₃, x₄] (monom5ToFlat D L) = evalMonom5 x₀ x₁ x₂ x₃ x₄ L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e₀, e₁, e₂, e₃, e₄, c⟩
    simp only [validMonom5, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨h0, h1, h2, h3, h4⟩, htl⟩ := hv
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) h0
    simp only [monom5ToFlat, evalRadixFlat, evalMonom5, ih htl]
    congr 1
    let k := e₀ + D * (e₁ + D * (e₂ + D * (e₃ + D * e₄)))
    have q1 : k / D = e₁ + D * (e₂ + D * (e₃ + D * e₄)) := by
      dsimp [k]; rw [mul_comm D, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h0, zero_add]
    have q2 : (e₁ + D * (e₂ + D * (e₃ + D * e₄))) / D = e₂ + D * (e₃ + D * e₄) := by
      rw [mul_comm D, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h1, zero_add]
    have q3 : (e₂ + D * (e₃ + D * e₄)) / D = e₃ + D * e₄ := by
      rw [mul_comm D, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h2, zero_add]
    have q4 : (e₃ + D * e₄) / D = e₄ := by
      rw [mul_comm D, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt h3, zero_add]
    have d0 : k % D = e₀ := by dsimp [k]; rw [mul_comm D, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    have d1 : (k / D) % D = e₁ := by rw [q1, mul_comm D, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    have d2 : (k / D ^ 2) % D = e₂ := by
      rw [sq, ← Nat.div_div_eq_div_mul, q1, q2, mul_comm D, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    have d3 : (k / D ^ 3) % D = e₃ := by
      rw [show D ^ 3 = D * D * D by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        q1, q2, q3, mul_comm D, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]
    have d4 : (k / D ^ 4) % D = e₄ := by
      rw [show D ^ 4 = D * D * D * D by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, q1, q2, q3, q4, Nat.mod_eq_of_lt h4]
    dsimp only [k] at d0 d1 d2 d3 d4
    rw [Fin.prod_univ_five]
    have hvec2 : (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → R) 2 = x₂ := rfl
    have hvec3 : (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → R) 3 = x₃ := rfl
    have hvec4 : (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → R) 4 = x₄ := rfl
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, hvec3, hvec4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      pow_zero, Nat.div_one, pow_one, d0, d1, d2, d3, d4, mul_assoc]; rfl

def scaleBivRow (D kf : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (ed, c) :: rest => (kf + D * ed, c) :: scaleBivRow D kf rest

lemma evalRadixFlat_scaleBivRow {R : Type*} [CommSemiring R] {D kf : ℕ}
    (hkf : kf < D) (f d B : R) (L : List (ℕ × ℕ)) (hd : degLtFlat D L = true) :
    evalRadixFlat 3 D ![f, d, B] (scaleBivRow D kf L) =
      ((toUniFlat L).map (Nat.castRingHom R)).eval d * f ^ kf := by
  have hD_pos : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hkf
  induction L with
  | nil => simp [scaleBivRow, evalRadixFlat, toUniFlat]
  | cons hd_el tl ih =>
    rcases hd_el with ⟨ed, c⟩
    simp only [degLtFlat, Bool.and_eq_true, Nat.ble_eq] at hd
    have hed : ed < D := Nat.lt_of_succ_le hd.1
    simp only [scaleBivRow, evalRadixFlat, toUniFlat, Polynomial.map_add, Polynomial.map_monomial,
      Nat.coe_castRingHom, Polynomial.eval_add, Polynomial.eval_monomial, ih hd.2, add_mul]
    refine congrArg (· + ((toUniFlat tl).map (Nat.castRingHom R)).eval d * f ^ kf) ?_
    rw [Fin.prod_univ_three]
    have h0 : ((kf + D * ed) / 1) % D = kf := by
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkf]
    have h1 : ((kf + D * ed) / D ^ 1) % D = ed := by
      rw [pow_one, Nat.add_mul_div_left _ _ hD_pos, Nat.div_eq_of_lt hkf, zero_add,
        Nat.mod_eq_of_lt hed]
    have h2 : ((kf + D * ed) / D ^ 2) % D = 0 := by
      have hlt : kf + D * ed < D ^ 2 := by
        calc kf + D * ed < D + D * ed := Nat.add_lt_add_right hkf _
          _ = D * (ed + 1) := by rw [mul_add, mul_one, add_comm]
          _ ≤ D * D := Nat.mul_le_mul_left D hd.1
          _ = D ^ 2 := by rw [sq]
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, h0, h1, h2, mul_one]
    rw [mul_comm (f ^ kf) (d ^ ed), ← mul_assoc]

def encodeBivAux (D : ℕ) : ℕ → List (List (ℕ × ℕ)) → BlockTree
  | _, [] => .leaf 0 []
  | kf, L :: rest => .node (.leaf 0 (scaleBivRow D kf L)) (encodeBivAux D (kf + 1) rest)

lemma evalRadixTree_encodeBivAux {R : Type*} [CommSemiring R] {D : ℕ}
    (f d B : R) :
    ∀ (kf : ℕ) (rows : List (List (ℕ × ℕ))),
      kf + rows.length ≤ D →
      (∀ L ∈ rows, degLtFlat D L = true) →
      evalRadixTree 3 D ![f, d, B] (encodeBivAux D kf rows) =
        ∑ i : Fin rows.length,
          (((toUniFlat (rows.get i)).map (Nat.castRingHom R)).eval d) * f ^ (kf + i.val)
  | _, [], _, _ => by simp [encodeBivAux, evalRadixTree, shiftList, evalRadixFlat]
  | kf, L :: rest, hlen, hdeg => by
    have hkf : kf < D := by simp only [List.length_cons] at hlen; omega
    have hdL : degLtFlat D L = true := hdeg L List.mem_cons_self
    have hdRest : ∀ L' ∈ rest, degLtFlat D L' = true :=
      fun L' hm => hdeg L' (List.mem_cons_of_mem L hm)
    simp only [encodeBivAux, evalRadixTree, shiftList_zero]
    rw [evalRadixFlat_scaleBivRow hkf f d B L hdL,
      evalRadixTree_encodeBivAux f d B (kf + 1) rest (by simp only [List.length_cons] at hlen; omega) hdRest]
    symm
    change ∑ i : Fin (rest.length + 1),
        (((toUniFlat ((L :: rest).get i)).map (Nat.castRingHom R)).eval d) * f ^ (kf + i.val) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega

/-! ### 4. Fast Decidable Degree Bound & Modular Hermite Row Checker -/

def degLeFlat (degB : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (e, _) :: rest => Nat.ble e degB && degLeFlat degB rest

lemma natDegree_map_toUniFlat_le {R : Type*} [Semiring R] (degB : ℕ) (L : List (ℕ × ℕ))
    (h : degLeFlat degB L = true) :
    ((toUniFlat L).map (Nat.castRingHom R)).natDegree ≤ degB := by
  induction L with
  | nil => simp [toUniFlat]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [degLeFlat, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [toUniFlat, Polynomial.map_add, Polynomial.map_monomial]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (ih h.2))
    exact (Polynomial.natDegree_monomial_le _).trans h.1

lemma natDegree_intPoly_of_degLeFlat (degB : ℕ) (Lpos Lneg : List (ℕ × ℕ))
    (hp : degLeFlat degB Lpos = true) (hn : degLeFlat degB Lneg = true) :
    ((toUniFlat Lpos).map (Nat.castRingHom ℤ) -
      (toUniFlat Lneg).map (Nat.castRingHom ℤ)).natDegree ≤ degB :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_map_toUniFlat_le degB Lpos hp) (natDegree_map_toUniFlat_le degB Lneg hn))

def dotEval1 : List (List (ℕ × ℕ)) → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | m :: ms, t :: ts, acc => dotEval1 ms ts (acc + evalOneFlat m 0 * t)

def dotEvalKron (B : ℕ) : List (List (ℕ × ℕ)) → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | m :: ms, t :: ts, acc => dotEvalKron B ms ts (Nat.add acc (Nat.mul (evalKron B m) t))

noncomputable def dotUniPoly : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ)) → Polynomial ℕ
  | [], _ => 0
  | _, [] => 0
  | m :: ms, t :: ts => toUniFlat m * toUniFlat t + dotUniPoly ms ts

lemma dotEval1_eq :
    ∀ (ms ts : List (List (ℕ × ℕ))) (acc : ℕ),
      dotEval1 ms (ts.map (fun L => evalOneFlat L 0)) acc = acc + (dotUniPoly ms ts).eval 1
  | [], _, acc => by simp [dotEval1, dotUniPoly]
  | _ :: _, [], acc => by simp [dotEval1, dotUniPoly]
  | m :: ms, t :: ts, acc => by
    simp only [List.map_cons, dotEval1, dotUniPoly, Polynomial.eval_add, Polynomial.eval_mul,
      ← evalOneFlat_zero]
    rw [dotEval1_eq ms ts _]
    ring

lemma dotEvalKron_eq (B : ℕ) :
    ∀ (ms ts : List (List (ℕ × ℕ))) (acc : ℕ),
      (∀ m ∈ ms, sortedFrom 0 m = true) →
      (∀ t ∈ ts, sortedFrom 0 t = true) →
      dotEvalKron B ms (ts.map (evalKron B)) acc = acc + (dotUniPoly ms ts).eval B
  | [], _, acc, _, _ => by simp [dotEvalKron, dotUniPoly]
  | _ :: _, [], acc, _, _ => by simp [dotEvalKron, dotUniPoly]
  | m :: ms, t :: ts, acc, hm, ht => by
    simp only [List.map_cons, dotEvalKron, dotUniPoly, Polynomial.eval_add, Polynomial.eval_mul]
    rw [evalKron_eq B m (hm m List.mem_cons_self), evalKron_eq B t (ht t List.mem_cons_self),
      dotEvalKron_eq B ms ts _ (fun x hx => hm x (List.mem_cons_of_mem m hx))
        (fun x hx => ht x (List.mem_cons_of_mem t hx))]
    change acc + (toUniFlat m).eval B * (toUniFlat t).eval B + (dotUniPoly ms ts).eval B = _
    ring

end MultiplicationBudget.BReflection.Kronecker
