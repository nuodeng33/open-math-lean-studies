module

public import Ch6Upper.Seven42Data
public import Ch6Upper.PolyBallBridge
public import Spectra.Extension

/-!
# Real 7-Gate Polynomial Model and `B224` Soundness for `SEVEN-42` (pp. 120–121)

Defines:
1. The exact 7-gate real polynomial map `seven42Poly : VecN 43 → ℝ[X]` (`p_8, p_26` fixed at
   `seed42[8]/2^120` and `seed42[26]/2^120`) and proves `Computes (inputs ℝ) 7 (seven42Poly z)`
   and `(seven42Poly z).natDegree ≤ 42` for all `z : VecN 43`.
2. The computable `B224` forward evaluator `evalSeven42Box` and Jacobian column evaluator
   `evalSeven42JacCol` using the exact factored identity
   `q - p = (2 d + lin_q + lin_p)(lin_q - lin_p) + (v_p - v_q)(v_p + v_q)` (degree `≤ 18`
   identically, eliminating degree-24 cancellation).
3. Full `PolyMem`, `PolyAnalyticAt`, and `PolyDiffAt` soundness connecting `evalSeven42Box` and
   `evalSeven42JacCol` to `seven42Map` and `fderiv ℝ seven42Map`.
-/

@[expose] public section

namespace Ch6Upper.Seven42

open Polynomial MultiplicationBudget
open Ch6Upper.Dyadic224

/-! ### 1. Active Parameter Indexing & Seed Center -/

def activeIdx42List : List Nat :=
  (List.range 45).filter (fun i => i != 8 && i != 26)

lemma activeIdx42List_length : activeIdx42List.length = 43 := by decide +kernel

/-- Maps a full parameter index `i ∈ {0..44}` to `some k` (`k < 43`) if active, or `none` if
`i ∈ {8, 26}`. -/
def activePos42 (i : Nat) : Option (Fin 43) :=
  if h8 : i < 8 then some ⟨i, by omega⟩
  else if i = 8 then none
  else if h26 : i < 26 then some ⟨i - 1, by omega⟩
  else if i = 26 then none
  else if h45 : i < 45 then some ⟨i - 2, by omega⟩
  else none

def activeFullIdx42 (k : Fin 43) : Nat :=
  if k.val < 8 then k.val
  else if k.val < 25 then k.val + 1
  else k.val + 2

lemma activePos42_activeFullIdx42 (k : Fin 43) : activePos42 (activeFullIdx42 k) = some k := by
  unfold activePos42 activeFullIdx42
  by_cases h1 : k.val < 8
  · simp [h1]
  · by_cases h2 : k.val < 25
    · have ha : ¬ k.val + 1 < 8 := by omega
      have hb : k.val + 1 ≠ 8 := by omega
      have hc : k.val + 1 < 26 := by omega
      simp [h1, h2, ha, hb, hc]
    · have ha : ¬ k.val + 2 < 8 := by omega
      have hb : k.val + 2 ≠ 8 := by omega
      have hc : ¬ k.val + 2 < 26 := by omega
      have hd : k.val + 2 ≠ 26 := by omega
      have he : k.val + 2 < 45 := by omega
      simp [h1, h2, ha, hb, hc, hd, he]

lemma activePos42_eq_some_iff (i : Nat) (k : Fin 43) :
    activePos42 i = some k ↔ i = activeFullIdx42 k := by
  constructor
  · intro h
    unfold activePos42 at h
    unfold activeFullIdx42
    by_cases h1 : i < 8
    · simp only [h1, ↓reduceDIte] at h; cases h; simp [h1]
    · by_cases h2 : i = 8
      · simp only [h2, ↓reduceIte] at h; cases h
      · by_cases h3 : i < 26
        · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at h; cases h
          have ha : ¬ i - 1 < 8 := by omega
          have hb : i - 1 < 25 := by omega
          simp only [ha, hb, ↓reduceIte]; omega
        · by_cases h4 : i = 26
          · simp only [h4, ↓reduceIte] at h; cases h
          · by_cases h5 : i < 45
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte] at h; cases h
              have ha : ¬ i - 2 < 8 := by omega
              have hb : ¬ i - 2 < 25 := by omega
              simp only [ha, hb, ↓reduceIte]; omega
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte] at h; cases h
  · rintro rfl
    exact activePos42_activeFullIdx42 k

noncomputable def U120R : ℝ := (2 : ℝ) ^ (120 : ℕ)

noncomputable def seedParam42 (i : Nat) : ℝ :=
  (listGetInt seed42 i : ℝ) / U120R

noncomputable def z0_42 : VecN 43 :=
  fun k => seedParam42 (activeFullIdx42 k)

noncomputable def yStar42 : VecN 43 :=
  fun i => if i.val = 42 then 1 else 0

noncomputable def R42 : ℝ := (2 : ℝ) ^ (-(60 : ℤ))

noncomputable def param42 (z : VecN 43) (i : Nat) : ℝ :=
  match activePos42 i with
  | some k => z k
  | none => seedParam42 i

lemma param42_at_center (i : Nat) (_hi : i < 45) : param42 z0_42 i = seedParam42 i := by
  unfold param42 z0_42
  cases h : activePos42 i with
  | none => rfl
  | some k =>
    have heq := (activePos42_eq_some_iff i k).mp h
    rw [heq]

/-! ### 2. Real 7-Gate Polynomial Map `seven42Poly` -/

noncomputable section

def linComb3 (c0 c1 c2 : ℝ) (b0 b1 b2 : ℝ[X]) : ℝ[X] :=
  C c0 * b0 + C c1 * b1 + C c2 * b2

def linComb4 (c0 c1 c2 c3 : ℝ) (b0 b1 b2 b3 : ℝ[X]) : ℝ[X] :=
  C c0 * b0 + C c1 * b1 + C c2 * b2 + C c3 * b3

def linComb6 (c0 c1 c2 c3 c4 c5 : ℝ) (b0 b1 b2 b3 b4 b5 : ℝ[X]) : ℝ[X] :=
  C c0 * b0 + C c1 * b1 + C c2 * b2 + C c3 * b3 + C c4 * b4 + C c5 * b5

/-- Full real state of the 7-gate `SEVEN-42` circuit at `z : VecN 43`. -/
structure RealState42 where
  p : Nat → ℝ
  x : ℝ[X]
  x2 : ℝ[X]
  c4 : ℝ[X]
  t : ℝ
  at_ : ℝ
  v : ℝ
  raw : ℝ[X]
  t6 : ℝ[X]
  u_d : ℝ[X]
  v_d : ℝ[X]
  d_raw : ℝ[X]
  c6 : ℝ
  d1 : ℝ[X]
  c4_ : ℝ
  d2 : ℝ[X]
  c2 : ℝ
  d3 : ℝ[X]
  c1 : ℝ
  d4 : ℝ[X]
  c0 : ℝ
  d : ℝ[X]
  lin_p : ℝ[X]
  u_p : ℝ[X]
  v_p : ℝ[X]
  p_poly : ℝ[X]
  lin_q : ℝ[X]
  u_q : ℝ[X]
  v_q : ℝ[X]
  q_poly : ℝ[X]
  z_poly : ℝ[X]
  f_poly : ℝ[X]
  g_poly : ℝ[X]
  out_poly : ℝ[X]

def rDiffSq (u v : ℝ[X]) : ℝ[X] := (u - v) * (u + v)
def rSubCoeff (poly basis : ℝ[X]) (deg : Nat) : ℝ[X] :=
  poly - C (poly.coeff deg) * basis

def evalReal42 (z : VecN 43) : RealState42 :=
  let p := param42 z
  let x : ℝ[X] := X
  let x2 : ℝ[X] := X ^ 2
  let c4 : ℝ[X] := x2 * (x2 + C (p 0) * x)
  let t : ℝ := p 1 - p 0
  let at_ : ℝ := p 0 * t
  let v : ℝ := p 2 + p 0 * at_
  let raw : ℝ[X] := (c4 + C v * x) * (x2 + C t * x)
  let t6 : ℝ[X] := raw - C at_ * c4 - C (t * v) * x2
  let u_d : ℝ[X] := t6 + linComb3 (p 3) (p 4) (p 5) x x2 c4
  let v_d : ℝ[X] := linComb3 (p 6) (p 7) (p 8) x x2 c4
  let d_raw : ℝ[X] := rDiffSq u_d v_d
  let c6 : ℝ := d_raw.coeff 6
  let d1 : ℝ[X] := rSubCoeff d_raw t6 6
  let c4_ : ℝ := d1.coeff 4
  let d2 : ℝ[X] := rSubCoeff d1 c4 4
  let c2 : ℝ := d2.coeff 2
  let d3 : ℝ[X] := rSubCoeff d2 x2 2
  let c1 : ℝ := d3.coeff 1
  let d4 : ℝ[X] := rSubCoeff d3 x 1
  let c0 : ℝ := d4.coeff 0
  let d : ℝ[X] := rSubCoeff d4 1 0
  let lin_p : ℝ[X] := linComb4 (p 9) (p 10) (p 11) (p 12) x x2 c4 t6
  let u_p : ℝ[X] := d + lin_p
  let v_p : ℝ[X] := linComb4 (p 13) (p 14) (p 15) (p 16) x x2 c4 t6
  let p_poly : ℝ[X] := rDiffSq u_p v_p
  let lin_q : ℝ[X] := linComb4 (p 17) (p 18) (p 19) (p 20) x x2 c4 t6
  let u_q : ℝ[X] := d + lin_q
  let v_q : ℝ[X] := linComb4 (p 21) (p 22) (p 23) (p 24) x x2 c4 t6
  let q_poly : ℝ[X] := rDiffSq u_q v_q
  let z_poly : ℝ[X] := q_poly - p_poly
  let f_poly : ℝ[X] := p_poly + C (p 25) * z_poly + linComb6 (p 27) (p 28) (p 29) (p 30) (p 31) (p 32) 1 x x2 c4 t6 d
  let g_poly : ℝ[X] := C (p 26) * z_poly + linComb6 (p 33) (p 34) (p 35) (p 36) (p 37) (p 38) 1 x x2 c4 t6 d
  let out_poly : ℝ[X] := f_poly * g_poly + linComb6 (p 39) (p 40) (p 41) (p 42) (p 43) (p 44) 1 x x2 c4 t6 d
  ⟨p, x, x2, c4, t, at_, v, raw, t6, u_d, v_d, d_raw, c6, d1, c4_, d2, c2, d3, c1, d4, c0, d,
   lin_p, u_p, v_p, p_poly, lin_q, u_q, v_q, q_poly, z_poly, f_poly, g_poly, out_poly⟩

def seven42Poly (z : VecN 43) : ℝ[X] := (evalReal42 z).out_poly

def seven42Map (z : VecN 43) : VecN 43 :=
  fun i => (seven42Poly z).coeff i.val

/-- Exact algebraic cancellation identity: `q_poly - p_poly` equals the degree-`≤ 18` factored form. -/
lemma z_poly_factored (z : VecN 43) :
    (evalReal42 z).z_poly =
      (C 2 * (evalReal42 z).d + ((evalReal42 z).lin_q + (evalReal42 z).lin_p)) *
        ((evalReal42 z).lin_q - (evalReal42 z).lin_p) +
      ((evalReal42 z).v_p - (evalReal42 z).v_q) * ((evalReal42 z).v_p + (evalReal42 z).v_q) := by
  dsimp only [evalReal42, rDiffSq]
  have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := by rw [map_ofNat]
  rw [h2]; ring

private lemma natDegree_C_mul_le (c : ℝ) (P : ℝ[X]) : (C c * P).natDegree ≤ P.natDegree :=
  (natDegree_mul_le (p := C c) (q := P)).trans (by simp [natDegree_C])

private lemma natDegree_linComb3_le {d : ℕ} (c0 c1 c2 : ℝ) {b0 b1 b2 : ℝ[X]}
    (h0 : b0.natDegree ≤ d) (h1 : b1.natDegree ≤ d) (h2 : b2.natDegree ≤ d) :
    (linComb3 c0 c1 c2 b0 b1 b2).natDegree ≤ d := by
  unfold linComb3
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h0) ((natDegree_C_mul_le _ _).trans h1)))
    ((natDegree_C_mul_le _ _).trans h2))

private lemma natDegree_add_le_of_nat {d : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P + Q).natDegree ≤ d :=
  (natDegree_add_le P Q).trans (max_le hP hQ)

private lemma natDegree_sub_le_of_nat {d : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P - Q).natDegree ≤ d :=
  (natDegree_sub_le P Q).trans (max_le hP hQ)

private lemma natDegree_mul_le_of_nat {d1 d2 : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d1) (hQ : Q.natDegree ≤ d2) : (P * Q).natDegree ≤ d1 + d2 :=
  (natDegree_mul_le (p := P) (q := Q)).trans (Nat.add_le_add hP hQ)

private lemma natDegree_linComb4_le {d : ℕ} (c0 c1 c2 c3 : ℝ) {b0 b1 b2 b3 : ℝ[X]}
    (h0 : b0.natDegree ≤ d) (h1 : b1.natDegree ≤ d) (h2 : b2.natDegree ≤ d) (h3 : b3.natDegree ≤ d) :
    (linComb4 c0 c1 c2 c3 b0 b1 b2 b3).natDegree ≤ d := by
  unfold linComb4
  exact natDegree_add_le_of_nat
    (natDegree_add_le_of_nat
      (natDegree_add_le_of_nat ((natDegree_C_mul_le _ _).trans h0) ((natDegree_C_mul_le _ _).trans h1))
      ((natDegree_C_mul_le _ _).trans h2))
    ((natDegree_C_mul_le _ _).trans h3)

private lemma natDegree_linComb6_le {d : ℕ} (c0 c1 c2 c3 c4 c5 : ℝ) {b0 b1 b2 b3 b4 b5 : ℝ[X]}
    (h0 : b0.natDegree ≤ d) (h1 : b1.natDegree ≤ d) (h2 : b2.natDegree ≤ d)
    (h3 : b3.natDegree ≤ d) (h4 : b4.natDegree ≤ d) (h5 : b5.natDegree ≤ d) :
    (linComb6 c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5).natDegree ≤ d := by
  unfold linComb6
  exact natDegree_add_le_of_nat
    (natDegree_add_le_of_nat
      (natDegree_add_le_of_nat
        (natDegree_add_le_of_nat
          (natDegree_add_le_of_nat ((natDegree_C_mul_le _ _).trans h0) ((natDegree_C_mul_le _ _).trans h1))
          ((natDegree_C_mul_le _ _).trans h2))
        ((natDegree_C_mul_le _ _).trans h3))
      ((natDegree_C_mul_le _ _).trans h4))
    ((natDegree_C_mul_le _ _).trans h5)

theorem seven42Poly_natDegree_le (z : VecN 43) : (seven42Poly z).natDegree ≤ 42 := by
  unfold seven42Poly
  have hx : (evalReal42 z).x.natDegree ≤ 1 := by simp [evalReal42]
  have hx2 : (evalReal42 z).x2.natDegree ≤ 2 := by simp [evalReal42]
  have hc4 : (evalReal42 z).c4.natDegree ≤ 4 := by
    change ((evalReal42 z).x2 * ((evalReal42 z).x2 + C ((evalReal42 z).p 0) * (evalReal42 z).x)).natDegree ≤ 4
    exact natDegree_mul_le_of_nat hx2 (natDegree_add_le_of_nat hx2 ((natDegree_C_mul_le _ _).trans (hx.trans (by omega))))
  have hraw : (evalReal42 z).raw.natDegree ≤ 6 := by
    change (((evalReal42 z).c4 + C (evalReal42 z).v * (evalReal42 z).x) *
      ((evalReal42 z).x2 + C (evalReal42 z).t * (evalReal42 z).x)).natDegree ≤ 6
    exact natDegree_mul_le_of_nat
      (natDegree_add_le_of_nat hc4 ((natDegree_C_mul_le _ _).trans (hx.trans (by omega))))
      (natDegree_add_le_of_nat hx2 ((natDegree_C_mul_le _ _).trans (hx.trans (by omega))))
  have ht6 : (evalReal42 z).t6.natDegree ≤ 6 := by
    change ((evalReal42 z).raw - C (evalReal42 z).at_ * (evalReal42 z).c4 -
      C ((evalReal42 z).t * (evalReal42 z).v) * (evalReal42 z).x2).natDegree ≤ 6
    exact natDegree_sub_le_of_nat
      (natDegree_sub_le_of_nat hraw ((natDegree_C_mul_le _ _).trans (hc4.trans (by omega))))
      ((natDegree_C_mul_le _ _).trans (hx2.trans (by omega)))
  have hud : (evalReal42 z).u_d.natDegree ≤ 6 := by
    change ((evalReal42 z).t6 + linComb3 _ _ _ (evalReal42 z).x (evalReal42 z).x2 (evalReal42 z).c4).natDegree ≤ 6
    exact natDegree_add_le_of_nat ht6
      (natDegree_linComb3_le _ _ _ (hx.trans (by omega)) (hx2.trans (by omega)) (hc4.trans (by omega)))
  have hvd : (evalReal42 z).v_d.natDegree ≤ 6 :=
    natDegree_linComb3_le _ _ _ (hx.trans (by omega)) (hx2.trans (by omega)) (hc4.trans (by omega))
  have hdraw : (evalReal42 z).d_raw.natDegree ≤ 12 :=
    natDegree_mul_le_of_nat (natDegree_sub_le_of_nat hud hvd) (natDegree_add_le_of_nat hud hvd)
  have hd1 : (evalReal42 z).d1.natDegree ≤ 12 :=
    natDegree_sub_le_of_nat hdraw ((natDegree_C_mul_le _ _).trans (ht6.trans (by omega)))
  have hd2 : (evalReal42 z).d2.natDegree ≤ 12 :=
    natDegree_sub_le_of_nat hd1 ((natDegree_C_mul_le _ _).trans (hc4.trans (by omega)))
  have hd3 : (evalReal42 z).d3.natDegree ≤ 12 :=
    natDegree_sub_le_of_nat hd2 ((natDegree_C_mul_le _ _).trans (hx2.trans (by omega)))
  have hd4 : (evalReal42 z).d4.natDegree ≤ 12 :=
    natDegree_sub_le_of_nat hd3 ((natDegree_C_mul_le _ _).trans (hx.trans (by omega)))
  have hd : (evalReal42 z).d.natDegree ≤ 12 :=
    natDegree_sub_le_of_nat hd4 ((natDegree_C_mul_le _ _).trans (by simp))
  have hlp : (evalReal42 z).lin_p.natDegree ≤ 6 :=
    natDegree_linComb4_le _ _ _ _ (hx.trans (by omega)) (hx2.trans (by omega)) (hc4.trans (by omega)) ht6
  have hup : (evalReal42 z).u_p.natDegree ≤ 12 := natDegree_add_le_of_nat hd (hlp.trans (by omega))
  have hvp : (evalReal42 z).v_p.natDegree ≤ 6 :=
    natDegree_linComb4_le _ _ _ _ (hx.trans (by omega)) (hx2.trans (by omega)) (hc4.trans (by omega)) ht6
  have hp_poly : (evalReal42 z).p_poly.natDegree ≤ 24 :=
    natDegree_mul_le_of_nat (natDegree_sub_le_of_nat hup (hvp.trans (by omega)))
      (natDegree_add_le_of_nat hup (hvp.trans (by omega)))
  have hlq : (evalReal42 z).lin_q.natDegree ≤ 6 :=
    natDegree_linComb4_le _ _ _ _ (hx.trans (by omega)) (hx2.trans (by omega)) (hc4.trans (by omega)) ht6
  have hvq : (evalReal42 z).v_q.natDegree ≤ 6 :=
    natDegree_linComb4_le _ _ _ _ (hx.trans (by omega)) (hx2.trans (by omega)) (hc4.trans (by omega)) ht6
  have hz : (evalReal42 z).z_poly.natDegree ≤ 18 := by
    rw [z_poly_factored z]
    refine natDegree_add_le_of_nat ?_ ?_
    · exact natDegree_mul_le_of_nat
        (natDegree_add_le_of_nat ((natDegree_C_mul_le _ _).trans hd)
          (natDegree_add_le_of_nat (hlq.trans (by omega)) (hlp.trans (by omega))))
        (natDegree_sub_le_of_nat hlq hlp)
    · exact (natDegree_mul_le_of_nat (natDegree_sub_le_of_nat hvp hvq)
        (natDegree_add_le_of_nat hvp hvq)).trans (by omega)
  have hf : (evalReal42 z).f_poly.natDegree ≤ 24 := by
    refine natDegree_add_le_of_nat
      (natDegree_add_le_of_nat hp_poly ((natDegree_C_mul_le _ _).trans (hz.trans (by omega))))
      (natDegree_linComb6_le _ _ _ _ _ _ (by simp) (hx.trans (by omega)) (hx2.trans (by omega))
        (hc4.trans (by omega)) (ht6.trans (by omega)) (hd.trans (by omega)))
  have hg : (evalReal42 z).g_poly.natDegree ≤ 18 := by
    refine natDegree_add_le_of_nat
      ((natDegree_C_mul_le _ _).trans hz)
      (natDegree_linComb6_le _ _ _ _ _ _ (by simp) (hx.trans (by omega)) (hx2.trans (by omega))
        (hc4.trans (by omega)) (ht6.trans (by omega)) (hd.trans (by omega)))
  exact natDegree_add_le_of_nat
    (natDegree_mul_le_of_nat hf hg)
    (natDegree_linComb6_le _ _ _ _ _ _ (by simp) (hx.trans (by omega)) (hx2.trans (by omega))
      (hc4.trans (by omega)) (ht6.trans (by omega)) (hd.trans (by omega)))

private lemma C_mul_mem {V : Space ℝ} {c : ℝ} {P : ℝ[X]} (hP : P ∈ V) : C c * P ∈ V := by
  simpa [Algebra.smul_def] using V.smul_mem c hP

private lemma linComb3_mem {V : Space ℝ} {c0 c1 c2 : ℝ} {b0 b1 b2 : ℝ[X]}
    (h0 : b0 ∈ V) (h1 : b1 ∈ V) (h2 : b2 ∈ V) : linComb3 c0 c1 c2 b0 b1 b2 ∈ V :=
  V.add_mem (V.add_mem (C_mul_mem h0) (C_mul_mem h1)) (C_mul_mem h2)

private lemma linComb4_mem {V : Space ℝ} {c0 c1 c2 c3 : ℝ} {b0 b1 b2 b3 : ℝ[X]}
    (h0 : b0 ∈ V) (h1 : b1 ∈ V) (h2 : b2 ∈ V) (h3 : b3 ∈ V) :
    linComb4 c0 c1 c2 c3 b0 b1 b2 b3 ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (C_mul_mem h0) (C_mul_mem h1)) (C_mul_mem h2)) (C_mul_mem h3)

private lemma linComb6_mem {V : Space ℝ} {c0 c1 c2 c3 c4 c5 : ℝ} {b0 b1 b2 b3 b4 b5 : ℝ[X]}
    (h0 : b0 ∈ V) (h1 : b1 ∈ V) (h2 : b2 ∈ V) (h3 : b3 ∈ V) (h4 : b4 ∈ V) (h5 : b5 ∈ V) :
    linComb6 c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5 ∈ V :=
  V.add_mem (V.add_mem (V.add_mem (V.add_mem (V.add_mem (C_mul_mem h0) (C_mul_mem h1))
    (C_mul_mem h2)) (C_mul_mem h3)) (C_mul_mem h4)) (C_mul_mem h5)

private lemma mem_sup_left' {V : Space ℝ} {q p : ℝ[X]} (hp : p ∈ V) :
    p ∈ V ⊔ Submodule.span ℝ {q} :=
  Submodule.mem_sup_left hp

private lemma mem_sup_self' {V : Space ℝ} {q : ℝ[X]} :
    q ∈ V ⊔ Submodule.span ℝ {q} :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)

/-- Every parameter `z : VecN 43` produces an actual 7-multiplication polynomial `seven42Poly z`. -/
theorem seven42Poly_computes (z : VecN 43) : Computes (inputs ℝ) 7 (seven42Poly z) := by
  let st := evalReal42 z
  have h1_0 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have hx_0 : st.x ∈ inputs ℝ := Submodule.subset_span (by simp [st, evalReal42])
  -- Gate 1: x2 = x * x
  refine Computes.gate hx_0 hx_0 ?_
  let V1 : Space ℝ := inputs ℝ ⊔ Submodule.span ℝ {st.x * st.x}
  have hx2_1 : st.x2 ∈ V1 := by
    have : st.x2 = st.x * st.x := by simp [st, evalReal42, sq]
    rw [this]; exact mem_sup_self'
  have h1_1 : (1 : ℝ[X]) ∈ V1 := mem_sup_left' h1_0
  have hx_1 : st.x ∈ V1 := mem_sup_left' hx_0
  -- Gate 2: c4 = x2 * (x2 + p0 * x)
  have hc4_r : st.x2 + C (st.p 0) * st.x ∈ V1 := V1.add_mem hx2_1 (C_mul_mem hx_1)
  refine Computes.gate hx2_1 hc4_r ?_
  let V2 : Space ℝ := V1 ⊔ Submodule.span ℝ {st.x2 * (st.x2 + C (st.p 0) * st.x)}
  have hc4_2 : st.c4 ∈ V2 := mem_sup_self'
  have h1_2 : (1 : ℝ[X]) ∈ V2 := mem_sup_left' h1_1
  have hx_2 : st.x ∈ V2 := mem_sup_left' hx_1
  have hx2_2 : st.x2 ∈ V2 := mem_sup_left' hx2_1
  -- Gate 3: raw = (c4 + v * x) * (x2 + t * x)
  have hraw_l : st.c4 + C st.v * st.x ∈ V2 := V2.add_mem hc4_2 (C_mul_mem hx_2)
  have hraw_r : st.x2 + C st.t * st.x ∈ V2 := V2.add_mem hx2_2 (C_mul_mem hx_2)
  refine Computes.gate hraw_l hraw_r ?_
  let V3 : Space ℝ := V2 ⊔ Submodule.span ℝ {(st.c4 + C st.v * st.x) * (st.x2 + C st.t * st.x)}
  have hraw_3 : st.raw ∈ V3 := mem_sup_self'
  have h1_3 : (1 : ℝ[X]) ∈ V3 := mem_sup_left' h1_2
  have hx_3 : st.x ∈ V3 := mem_sup_left' hx_2
  have hx2_3 : st.x2 ∈ V3 := mem_sup_left' hx2_2
  have hc4_3 : st.c4 ∈ V3 := mem_sup_left' hc4_2
  have ht6_3 : st.t6 ∈ V3 := V3.sub_mem (V3.sub_mem hraw_3 (C_mul_mem hc4_3)) (C_mul_mem hx2_3)
  -- Gate 4: d_raw = (u_d - v_d) * (u_d + v_d)
  have hud_3 : st.u_d ∈ V3 := V3.add_mem ht6_3 (linComb3_mem hx_3 hx2_3 hc4_3)
  have hvd_3 : st.v_d ∈ V3 := linComb3_mem hx_3 hx2_3 hc4_3
  refine Computes.gate (V3.sub_mem hud_3 hvd_3) (V3.add_mem hud_3 hvd_3) ?_
  let V4 : Space ℝ := V3 ⊔ Submodule.span ℝ {(st.u_d - st.v_d) * (st.u_d + st.v_d)}
  have hdraw_4 : st.d_raw ∈ V4 := mem_sup_self'
  have h1_4 : (1 : ℝ[X]) ∈ V4 := mem_sup_left' h1_3
  have hx_4 : st.x ∈ V4 := mem_sup_left' hx_3
  have hx2_4 : st.x2 ∈ V4 := mem_sup_left' hx2_3
  have hc4_4 : st.c4 ∈ V4 := mem_sup_left' hc4_3
  have ht6_4 : st.t6 ∈ V4 := mem_sup_left' ht6_3
  have hd1_4 : st.d1 ∈ V4 := V4.sub_mem hdraw_4 (C_mul_mem ht6_4)
  have hd2_4 : st.d2 ∈ V4 := V4.sub_mem hd1_4 (C_mul_mem hc4_4)
  have hd3_4 : st.d3 ∈ V4 := V4.sub_mem hd2_4 (C_mul_mem hx2_4)
  have hd4_4 : st.d4 ∈ V4 := V4.sub_mem hd3_4 (C_mul_mem hx_4)
  have hd_4 : st.d ∈ V4 := V4.sub_mem hd4_4 (C_mul_mem h1_4)
  -- Gate 5: p_poly = (u_p - v_p) * (u_p + v_p)
  have hup_4 : st.u_p ∈ V4 := V4.add_mem hd_4 (linComb4_mem hx_4 hx2_4 hc4_4 ht6_4)
  have hvp_4 : st.v_p ∈ V4 := linComb4_mem hx_4 hx2_4 hc4_4 ht6_4
  refine Computes.gate (V4.sub_mem hup_4 hvp_4) (V4.add_mem hup_4 hvp_4) ?_
  let V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {(st.u_p - st.v_p) * (st.u_p + st.v_p)}
  have hp_5 : st.p_poly ∈ V5 := mem_sup_self'
  have h1_5 : (1 : ℝ[X]) ∈ V5 := mem_sup_left' h1_4
  have hx_5 : st.x ∈ V5 := mem_sup_left' hx_4
  have hx2_5 : st.x2 ∈ V5 := mem_sup_left' hx2_4
  have hc4_5 : st.c4 ∈ V5 := mem_sup_left' hc4_4
  have ht6_5 : st.t6 ∈ V5 := mem_sup_left' ht6_4
  have hd_5 : st.d ∈ V5 := mem_sup_left' hd_4
  -- Gate 6: q_poly = (u_q - v_q) * (u_q + v_q)
  have huq_5 : st.u_q ∈ V5 := V5.add_mem hd_5 (linComb4_mem hx_5 hx2_5 hc4_5 ht6_5)
  have hvq_5 : st.v_q ∈ V5 := linComb4_mem hx_5 hx2_5 hc4_5 ht6_5
  refine Computes.gate (V5.sub_mem huq_5 hvq_5) (V5.add_mem huq_5 hvq_5) ?_
  let V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {(st.u_q - st.v_q) * (st.u_q + st.v_q)}
  have hq_6 : st.q_poly ∈ V6 := mem_sup_self'
  have h1_6 : (1 : ℝ[X]) ∈ V6 := mem_sup_left' h1_5
  have hx_6 : st.x ∈ V6 := mem_sup_left' hx_5
  have hx2_6 : st.x2 ∈ V6 := mem_sup_left' hx2_5
  have hc4_6 : st.c4 ∈ V6 := mem_sup_left' hc4_5
  have ht6_6 : st.t6 ∈ V6 := mem_sup_left' ht6_5
  have hd_6 : st.d ∈ V6 := mem_sup_left' hd_5
  have hp_6 : st.p_poly ∈ V6 := mem_sup_left' hp_5
  have hz_6 : st.z_poly ∈ V6 := V6.sub_mem hq_6 hp_6
  have hf_6 : st.f_poly ∈ V6 :=
    V6.add_mem (V6.add_mem hp_6 (C_mul_mem hz_6))
      (linComb6_mem h1_6 hx_6 hx2_6 hc4_6 ht6_6 hd_6)
  have hg_6 : st.g_poly ∈ V6 :=
    V6.add_mem (C_mul_mem hz_6)
      (linComb6_mem h1_6 hx_6 hx2_6 hc4_6 ht6_6 hd_6)
  -- Gate 7: out_poly = f_poly * g_poly + linComb6(...)
  refine Computes.gate hf_6 hg_6 ?_
  let V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {st.f_poly * st.g_poly}
  have hfg_7 : st.f_poly * st.g_poly ∈ V7 := mem_sup_self'
  have h1_7 : (1 : ℝ[X]) ∈ V7 := mem_sup_left' h1_6
  have hx_7 : st.x ∈ V7 := mem_sup_left' hx_6
  have hx2_7 : st.x2 ∈ V7 := mem_sup_left' hx2_6
  have hc4_7 : st.c4 ∈ V7 := mem_sup_left' hc4_6
  have ht6_7 : st.t6 ∈ V7 := mem_sup_left' ht6_6
  have hd_7 : st.d ∈ V7 := mem_sup_left' hd_6
  exact Computes.finish (V7.add_mem hfg_7 (linComb6_mem h1_7 hx_7 hx2_7 hc4_7 ht6_7 hd_7))

end

/-! ### 3. Computable `B224` Forward & Jacobian Evaluators -/

def bLin3 (c0 c1 c2 : B224) (b0 b1 b2 : List B224) : List B224 :=
  pAdd (pAdd (pScale c0 b0) (pScale c1 b1)) (pScale c2 b2)

def bLin4 (c0 c1 c2 c3 : B224) (b0 b1 b2 b3 : List B224) : List B224 :=
  pAdd (pAdd (pAdd (pScale c0 b0) (pScale c1 b1)) (pScale c2 b2)) (pScale c3 b3)

def bLin6 (c0 c1 c2 c3 c4 c5 : B224) (b0 b1 b2 b3 b4 b5 : List B224) : List B224 :=
  pAdd (pAdd (pAdd (pAdd (pAdd (pScale c0 b0) (pScale c1 b1)) (pScale c2 b2)) (pScale c3 b3))
    (pScale c4 b4)) (pScale c5 b5)

structure BallState42 where
  ps : List B224
  c4 : List B224
  t : B224
  at_ : B224
  v : B224
  raw : List B224
  t6 : List B224
  u_d : List B224
  v_d : List B224
  c6 : B224
  c4_ : B224
  c2 : B224
  c1 : B224
  c0 : B224
  d : List B224
  lin_p : List B224
  u_p : List B224
  v_p : List B224
  p_poly : List B224
  lin_q : List B224
  u_q : List B224
  v_q : List B224
  z_poly : List B224
  f_poly : List B224
  g_poly : List B224
  out_poly : List B224
  deriving DecidableEq

def bParam (ps : List B224) (i : Nat) : B224 := pGet ps i

def makeSeedBalls42 (rad : Nat) : List B224 :=
  (List.range 45).map fun i =>
    let m := listGetInt seed42 i * ((2 : Int) ^ 104)
    let r := if i == 8 || i == 26 then 0 else rad
    ⟨m, r⟩

def bDiffSq (u v : List B224) : List B224 := pMul (pSub u v) (pAdd u v)
def bSubCoeff (poly basis : List B224) (deg : Nat) : List B224 :=
  pSub poly (pScale (pGet poly deg) basis)

private lemma bDiffSq_mem {u v : ℝ[X]} {bu bv : List B224}
    (hu : PolyMem u bu) (hv : PolyMem v bv) :
    PolyMem (rDiffSq u v) (bDiffSq bu bv) :=
  polyMem_mul (polyMem_sub hu hv) (polyMem_add hu hv)

private lemma polyMem_C2_mul {p : ℝ[X]} {bp : List B224} (hp : PolyMem p bp) :
    PolyMem (C 2 * p) (pScaleInt 2 bp) := by
  have h := polyMem_scaleInt 2 hp
  rw [Int.cast_ofNat] at h
  exact h

private lemma polyMem_Cm2_mul {p : ℝ[X]} {bp : List B224} (hp : PolyMem p bp) :
    PolyMem (C (-2) * p) (pScaleInt (-2) bp) := by
  have h := polyMem_scaleInt (-2) hp
  rw [Int.cast_neg, Int.cast_ofNat] at h
  exact h

private lemma bSubCoeff_mem {p b : ℝ[X]} {bp bb : List B224} {deg : Nat}
    (hp : PolyMem p bp) (hb : PolyMem b bb) :
    PolyMem (rSubCoeff p b deg) (bSubCoeff bp bb deg) :=
  polyMem_sub hp (polyMem_scale (hp deg) hb)

structure BallPart1_42 where
  ps : List B224
  c4 : List B224
  t : B224
  at_ : B224
  v : B224
  raw : List B224
  t6 : List B224
  u_d : List B224
  v_d : List B224
  c6 : B224
  c4_ : B224
  c2 : B224
  c1 : B224
  c0 : B224
  d : List B224

def evalBall42Part1 (ps : List B224) : BallPart1_42 :=
  let p := bParam ps
  let x := pPower 1
  let x2 := pPower 2
  let one := pPower 0
  let c4 := pMul x2 (pAdd x2 (pScale (p 0) x))
  let t := bSub (p 1) (p 0)
  let at_ := bMul (p 0) t
  let v := bAdd (p 2) (bMul (p 0) at_)
  let raw := pMul (pAdd c4 (pScale v x)) (pAdd x2 (pScale t x))
  let t6 := pSub (pSub raw (pScale at_ c4)) (pScale (bMul t v) x2)
  let u_d := pAdd t6 (bLin3 (p 3) (p 4) (p 5) x x2 c4)
  let v_d := bLin3 (p 6) (p 7) (p 8) x x2 c4
  let d_raw := bDiffSq u_d v_d
  let c6 := pGet d_raw 6
  let d1 := bSubCoeff d_raw t6 6
  let c4_ := pGet d1 4
  let d2 := bSubCoeff d1 c4 4
  let c2 := pGet d2 2
  let d3 := bSubCoeff d2 x2 2
  let c1 := pGet d3 1
  let d4 := bSubCoeff d3 x 1
  let c0 := pGet d4 0
  let d := bSubCoeff d4 one 0
  ⟨ps, c4, t, at_, v, raw, t6, u_d, v_d, c6, c4_, c2, c1, c0, d⟩

def evalBall42Part2 (b1 : BallPart1_42) : BallState42 :=
  let p := bParam b1.ps
  let x := pPower 1
  let x2 := pPower 2
  let one := pPower 0
  let lin_p := bLin4 (p 9) (p 10) (p 11) (p 12) x x2 b1.c4 b1.t6
  let u_p := pAdd b1.d lin_p
  let v_p := bLin4 (p 13) (p 14) (p 15) (p 16) x x2 b1.c4 b1.t6
  let p_poly := bDiffSq u_p v_p
  let lin_q := bLin4 (p 17) (p 18) (p 19) (p 20) x x2 b1.c4 b1.t6
  let u_q := pAdd b1.d lin_q
  let v_q := bLin4 (p 21) (p 22) (p 23) (p 24) x x2 b1.c4 b1.t6
  let z_poly := pAdd
    (pMul (pAdd (pScaleInt 2 b1.d) (pAdd lin_q lin_p)) (pSub lin_q lin_p))
    (bDiffSq v_p v_q)
  let f_poly := pAdd (pAdd p_poly (pScale (p 25) z_poly))
    (bLin6 (p 27) (p 28) (p 29) (p 30) (p 31) (p 32) one x x2 b1.c4 b1.t6 b1.d)
  let g_poly := pAdd (pScale (p 26) z_poly)
    (bLin6 (p 33) (p 34) (p 35) (p 36) (p 37) (p 38) one x x2 b1.c4 b1.t6 b1.d)
  let out_poly := pAdd (pMul f_poly g_poly)
    (bLin6 (p 39) (p 40) (p 41) (p 42) (p 43) (p 44) one x x2 b1.c4 b1.t6 b1.d)
  ⟨b1.ps, b1.c4, b1.t, b1.at_, b1.v, b1.raw, b1.t6, b1.u_d, b1.v_d,
   b1.c6, b1.c4_, b1.c2, b1.c1, b1.c0, b1.d,
   lin_p, u_p, v_p, p_poly, lin_q, u_q, v_q, z_poly, f_poly, g_poly, out_poly⟩

def evalBall42From (ps : List B224) : BallState42 :=
  evalBall42Part2 (evalBall42Part1 ps)

def evalBall42 (rad : Nat) : BallState42 := evalBall42From (makeSeedBalls42 rad)

def padTo43 (p : List B224) : List B224 :=
  (List.range 43).map (pGet p)

def evalCenterRes42 : List B224 :=
  let st := evalBall42 0
  padTo43 (pSub st.out_poly (pPower 42))

def boxRad42 : Nat := (2 : Nat) ^ 164 -- 2^-60 * 2^224

def evalBoxState42 : BallState42 := evalBall42 boxRad42

/-- Directional derivative of `BallState42` with respect to full parameter index `idx ∈ {0..44}`. -/
def evalJacCol42 (st : BallState42) (idx : Nat) : List B224 :=
  let p := bParam st.ps
  let dp : Nat → B224 := fun i => if i == idx then bOne else bZero
  let one := pPower 0
  let x := pPower 1
  let x2 := pPower 2
  let basis6 (j : Nat) : List B224 :=
    match j with
    | 0 => one | 1 => x | 2 => x2 | 3 => st.c4 | 4 => st.t6 | _ => st.d
  let basis4 (j : Nat) : List B224 :=
    match j with
    | 0 => x | 1 => x2 | 2 => st.c4 | _ => st.t6
  let rawCol : List B224 :=
    if idx ≥ 39 then basis6 (idx - 39)
    else if idx ≥ 33 then pMul st.f_poly (basis6 (idx - 33))
    else if idx ≥ 27 then pMul (basis6 (idx - 27)) st.g_poly
    else if idx == 25 then pMul st.z_poly st.g_poly
    else if idx ≥ 17 then
      let dz :=
        if idx < 21 then pMul (pScaleInt 2 st.u_q) (basis4 (idx - 17))
        else pMul (pScaleInt (-2) st.v_q) (basis4 (idx - 21))
      let df := pScale (p 25) dz
      let dg := pScale (p 26) dz
      pAdd (pMul df st.g_poly) (pMul st.f_poly dg)
    else if idx ≥ 9 then
      let dp_poly :=
        if idx < 13 then pMul (pScaleInt 2 st.u_p) (basis4 (idx - 9))
        else pMul (pScaleInt (-2) st.v_p) (basis4 (idx - 13))
      let df := pScale (bSub bOne (p 25)) dp_poly
      let dg := pScale (bNeg (p 26)) dp_poly
      pAdd (pMul df st.g_poly) (pMul st.f_poly dg)
    else
      let dc4 := if idx == 0 then pMul x2 (pScale bOne x) else []
      let dt := bSub (dp 1) (dp 0)
      let dat := bAdd (bMul (dp 0) st.t) (bMul (p 0) dt)
      let dv := bAdd (dp 2) (bAdd (bMul (dp 0) st.at_) (bMul (p 0) dat))
      let raw_a := pAdd st.c4 (pScale st.v x)
      let raw_b := pAdd x2 (pScale st.t x)
      let draw_a := pAdd dc4 (pScale dv x)
      let draw_b := pScale dt x
      let draw := pAdd (pMul draw_a raw_b) (pMul raw_a draw_b)
      let dt6 := pSub
        (pSub draw (pAdd (pScale dat st.c4) (pScale st.at_ dc4)))
        (pScale (bAdd (bMul dt st.v) (bMul st.t dv)) x2)
      let dlin3 (s : Nat) :=
        pAdd (pAdd (pScale (dp s) x) (pScale (dp (s + 1)) x2))
          (pAdd (pScale (dp (s + 2)) st.c4) (pScale (p (s + 2)) dc4))
      let du_d := pAdd dt6 (dlin3 3)
      let dv_d := dlin3 6
      let dd_raw := pSub (pMul (pScaleInt 2 st.u_d) du_d) (pMul (pScaleInt 2 st.v_d) dv_d)
      let dc6 := pGet dd_raw 6
      let dd1 := pSub dd_raw (pAdd (pScale dc6 st.t6) (pScale st.c6 dt6))
      let dc4_ := pGet dd1 4
      let dd2 := pSub dd1 (pAdd (pScale dc4_ st.c4) (pScale st.c4_ dc4))
      let dc2 := pGet dd2 2
      let dd3 := pSub dd2 (pScale dc2 x2)
      let dc1 := pGet dd3 1
      let dd4 := pSub dd3 (pScale dc1 x)
      let dc0 := pGet dd4 0
      let dd := pSub dd4 (pScale dc0 one)
      let dlin4 (s : Nat) :=
        pAdd (pAdd (pScale (dp s) x) (pScale (dp (s + 1)) x2))
          (pAdd (pAdd (pScale (dp (s + 2)) st.c4) (pScale (p (s + 2)) dc4))
                (pAdd (pScale (dp (s + 3)) st.t6) (pScale (p (s + 3)) dt6)))
      let dlin_p := dlin4 9
      let du_p := pAdd dd dlin_p
      let dv_p := dlin4 13
      let dp_poly := pSub (pMul (pScaleInt 2 st.u_p) du_p) (pMul (pScaleInt 2 st.v_p) dv_p)
      let dlin_q := dlin4 17
      let dv_q := dlin4 21
      let s1 := pAdd (pScaleInt 2 st.d) (pAdd st.lin_q st.lin_p)
      let ds1 := pAdd (pScaleInt 2 dd) (pAdd dlin_q dlin_p)
      let s2 := pSub st.lin_q st.lin_p
      let ds2 := pSub dlin_q dlin_p
      let dz := pAdd
        (pAdd (pMul ds1 s2) (pMul s1 ds2))
        (pSub (pMul (pScaleInt 2 st.v_p) dv_p) (pMul (pScaleInt 2 st.v_q) dv_q))
      let dlin6 (s : Nat) :=
        pAdd (pAdd (pScale (p (s + 3)) dc4) (pScale (p (s + 4)) dt6)) (pScale (p (s + 5)) dd)
      let df := pAdd (pAdd dp_poly (pScale (p 25) dz)) (dlin6 27)
      let dg := pAdd (pScale (p 26) dz) (dlin6 33)
      pAdd (pAdd (pMul df st.g_poly) (pMul st.f_poly dg)) (dlin6 39)
  padTo43 rawCol

/-! ### 4. Soundness of `evalBall42` and `evalJacCol42` -/

section Soundness

private lemma pGet_padTo43 (p : List B224) (j : Nat) (hj : j < 43) :
    pGet (padTo43 p) j = pGet p j := by
  unfold padTo43
  rw [pGet_eq_getElem _ j (by simp [hj])]
  simp

private lemma bParam_makeSeedBalls42_mem (rad : Nat) (z : VecN 43)
    (hz : ∀ k : Fin 43, |z k - z0_42 k| ≤ (rad : ℝ) / U224R)
    (i : Nat) (hi : i < 45) :
    B224.Mem (param42 z i) (bParam (makeSeedBalls42 rad) i) := by
  unfold bParam makeSeedBalls42
  rw [pGet_eq_getElem _ i (by simp [hi])]
  simp only [List.getElem_map, List.getElem_range]
  have hmid : ((listGetInt seed42 i * ((2 : Int) ^ 104) : Int) : ℝ) / U224R = seedParam42 i := by
    unfold seedParam42 U120R U224R
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hpow : (2 : ℝ) ^ (224 : ℕ) = (2 : ℝ) ^ (120 : ℕ) * (2 : ℝ) ^ (104 : ℕ) := by
      rw [← pow_add]
    rw [hpow]
    field_simp
  unfold B224.Mem
  rw [hmid]
  unfold param42
  cases hpos : activePos42 i with
  | none =>
    have h826 : (i == 8 || i == 26) = true := by
      unfold activePos42 at hpos
      split_ifs at hpos <;> simp_all
    simp [h826]
  | some k =>
    have h826 : (i == 8 || i == 26) = false := by
      have hne8 : i ≠ 8 := by
        intro h8; subst h8; simp [activePos42] at hpos
      have hne26 : i ≠ 26 := by
        intro h26; subst h26; simp [activePos42] at hpos
      simp [hne8, hne26]
    have heq : i = activeFullIdx42 k := (activePos42_eq_some_iff i k).mp hpos
    simp only [h826, Bool.false_eq_true, ↓reduceIte]
    have hzk := hz k
    simpa [z0_42, ← heq] using hzk

private lemma bLin3_mem {c0 c1 c2 : ℝ} {b0 b1 b2 : ℝ[X]}
    {s0 s1 s2 : B224} {l0 l1 l2 : List B224}
    (hc0 : B224.Mem c0 s0) (hc1 : B224.Mem c1 s1) (hc2 : B224.Mem c2 s2)
    (hb0 : PolyMem b0 l0) (hb1 : PolyMem b1 l1) (hb2 : PolyMem b2 l2) :
    PolyMem (linComb3 c0 c1 c2 b0 b1 b2) (bLin3 s0 s1 s2 l0 l1 l2) :=
  polyMem_add (polyMem_add (polyMem_scale hc0 hb0) (polyMem_scale hc1 hb1)) (polyMem_scale hc2 hb2)

private lemma bLin4_mem {c0 c1 c2 c3 : ℝ} {b0 b1 b2 b3 : ℝ[X]}
    {s0 s1 s2 s3 : B224} {l0 l1 l2 l3 : List B224}
    (hc0 : B224.Mem c0 s0) (hc1 : B224.Mem c1 s1) (hc2 : B224.Mem c2 s2) (hc3 : B224.Mem c3 s3)
    (hb0 : PolyMem b0 l0) (hb1 : PolyMem b1 l1) (hb2 : PolyMem b2 l2) (hb3 : PolyMem b3 l3) :
    PolyMem (linComb4 c0 c1 c2 c3 b0 b1 b2 b3) (bLin4 s0 s1 s2 s3 l0 l1 l2 l3) :=
  polyMem_add (polyMem_add (polyMem_add (polyMem_scale hc0 hb0) (polyMem_scale hc1 hb1))
    (polyMem_scale hc2 hb2)) (polyMem_scale hc3 hb3)

private lemma bLin6_mem {c0 c1 c2 c3 c4 c5 : ℝ} {b0 b1 b2 b3 b4 b5 : ℝ[X]}
    {s0 s1 s2 s3 s4 s5 : B224} {l0 l1 l2 l3 l4 l5 : List B224}
    (hc0 : B224.Mem c0 s0) (hc1 : B224.Mem c1 s1) (hc2 : B224.Mem c2 s2)
    (hc3 : B224.Mem c3 s3) (hc4 : B224.Mem c4 s4) (hc5 : B224.Mem c5 s5)
    (hb0 : PolyMem b0 l0) (hb1 : PolyMem b1 l1) (hb2 : PolyMem b2 l2)
    (hb3 : PolyMem b3 l3) (hb4 : PolyMem b4 l4) (hb5 : PolyMem b5 l5) :
    PolyMem (linComb6 c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5)
      (bLin6 s0 s1 s2 s3 s4 s5 l0 l1 l2 l3 l4 l5) :=
  polyMem_add (polyMem_add (polyMem_add (polyMem_add (polyMem_add
    (polyMem_scale hc0 hb0) (polyMem_scale hc1 hb1)) (polyMem_scale hc2 hb2))
    (polyMem_scale hc3 hb3)) (polyMem_scale hc4 hb4)) (polyMem_scale hc5 hb5)

/-- Bundled membership of all intermediate states of `evalReal42 z` inside `evalBall42 rad`. -/
structure StateMem42 (r : RealState42) (b : BallState42) : Prop where
  hp : ∀ i < 45, B224.Mem (r.p i) (bParam b.ps i)
  hc4 : PolyMem r.c4 b.c4
  ht : B224.Mem r.t b.t
  hat : B224.Mem r.at_ b.at_
  hv : B224.Mem r.v b.v
  hraw : PolyMem r.raw b.raw
  ht6 : PolyMem r.t6 b.t6
  hu_d : PolyMem r.u_d b.u_d
  hv_d : PolyMem r.v_d b.v_d
  hc6 : B224.Mem r.c6 b.c6
  hc4_ : B224.Mem r.c4_ b.c4_
  hc2 : B224.Mem r.c2 b.c2
  hc1 : B224.Mem r.c1 b.c1
  hc0 : B224.Mem r.c0 b.c0
  hd : PolyMem r.d b.d
  hlin_p : PolyMem r.lin_p b.lin_p
  hu_p : PolyMem r.u_p b.u_p
  hv_p : PolyMem r.v_p b.v_p
  hp_poly : PolyMem r.p_poly b.p_poly
  hlin_q : PolyMem r.lin_q b.lin_q
  hu_q : PolyMem r.u_q b.u_q
  hv_q : PolyMem r.v_q b.v_q
  hz_poly : PolyMem r.z_poly b.z_poly
  hf_poly : PolyMem r.f_poly b.f_poly
  hg_poly : PolyMem r.g_poly b.g_poly
  hout_poly : PolyMem r.out_poly b.out_poly

private lemma z_poly_factored_raw (d lin_p v_p lin_q v_q : ℝ[X]) :
    rDiffSq (d + lin_q) v_q - rDiffSq (d + lin_p) v_p =
      (C 2 * d + (lin_q + lin_p)) * (lin_q - lin_p) + rDiffSq v_p v_q := by
  dsimp only [rDiffSq]; have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := by rw [map_ofNat]
  rw [h2]; ring

private structure Part1Mem42 (r : RealState42) (b1 : BallPart1_42) : Prop where
  hp : ∀ i < 45, B224.Mem (r.p i) (bParam b1.ps i)
  hc4 : PolyMem r.c4 b1.c4
  ht : B224.Mem r.t b1.t
  hat_ : B224.Mem r.at_ b1.at_
  hv : B224.Mem r.v b1.v
  hraw : PolyMem r.raw b1.raw
  ht6 : PolyMem r.t6 b1.t6
  hu_d : PolyMem r.u_d b1.u_d
  hv_d : PolyMem r.v_d b1.v_d
  hc6 : B224.Mem r.c6 b1.c6
  hc4_ : B224.Mem r.c4_ b1.c4_
  hc2 : B224.Mem r.c2 b1.c2
  hc1 : B224.Mem r.c1 b1.c1
  hc0 : B224.Mem r.c0 b1.c0
  hd : PolyMem r.d b1.d

private theorem evalBall42Part1_sound (ps : List B224) (z : VecN 43)
    (hp : ∀ i < 45, B224.Mem ((evalReal42 z).p i) (bParam ps i)) :
    Part1Mem42 (evalReal42 z) (evalBall42Part1 ps) := by
  have hp' : ∀ i < 45, B224.Mem (param42 z i) (bParam ps i) := hp
  unfold evalBall42Part1
  extract_lets bp bx bx2 bone bc4 bt bat_ bv braw bt6 bu_d bv_d bd_raw bc6 bd1 bc4_ bd2 bc2 bd3 bc1 bd4 bc0 bd
  have h1 : PolyMem (1 : ℝ[X]) bone := by simpa using polyMem_power 0
  have hx : PolyMem (evalReal42 z).x bx := by simpa [evalReal42] using polyMem_power 1
  have hx2 : PolyMem (evalReal42 z).x2 bx2 := by simpa [evalReal42] using polyMem_power 2
  have hc4 : PolyMem (evalReal42 z).c4 bc4 :=
    polyMem_mul hx2 (polyMem_add hx2 (polyMem_scale (hp' 0 (by omega)) hx))
  have ht : B224.Mem (evalReal42 z).t bt := bSub_mem (hp' 1 (by omega)) (hp' 0 (by omega))
  have hat : B224.Mem (evalReal42 z).at_ bat_ := bMul_mem (hp' 0 (by omega)) ht
  have hv : B224.Mem (evalReal42 z).v bv := bAdd_mem (hp' 2 (by omega)) (bMul_mem (hp' 0 (by omega)) hat)
  have hraw : PolyMem (evalReal42 z).raw braw :=
    polyMem_mul (polyMem_add hc4 (polyMem_scale hv hx)) (polyMem_add hx2 (polyMem_scale ht hx))
  have ht6 : PolyMem (evalReal42 z).t6 bt6 :=
    polyMem_sub (polyMem_sub hraw (polyMem_scale hat hc4)) (polyMem_scale (bMul_mem ht hv) hx2)
  have hu_d : PolyMem (evalReal42 z).u_d bu_d :=
    polyMem_add ht6 (bLin3_mem (hp' 3 (by omega)) (hp' 4 (by omega)) (hp' 5 (by omega)) hx hx2 hc4)
  have hv_d : PolyMem (evalReal42 z).v_d bv_d :=
    bLin3_mem (hp' 6 (by omega)) (hp' 7 (by omega)) (hp' 8 (by omega)) hx hx2 hc4
  have hdraw : PolyMem (evalReal42 z).d_raw bd_raw := bDiffSq_mem hu_d hv_d
  have hc6 : B224.Mem (evalReal42 z).c6 bc6 := hdraw 6
  have hd1 : PolyMem (evalReal42 z).d1 bd1 := bSubCoeff_mem hdraw ht6
  have hc4_ : B224.Mem (evalReal42 z).c4_ bc4_ := hd1 4
  have hd2 : PolyMem (evalReal42 z).d2 bd2 := bSubCoeff_mem hd1 hc4
  have hc2 : B224.Mem (evalReal42 z).c2 bc2 := hd2 2
  have hd3 : PolyMem (evalReal42 z).d3 bd3 := bSubCoeff_mem hd2 hx2
  have hc1 : B224.Mem (evalReal42 z).c1 bc1 := hd3 1
  have hd4 : PolyMem (evalReal42 z).d4 bd4 := bSubCoeff_mem hd3 hx
  have hc0 : B224.Mem (evalReal42 z).c0 bc0 := hd4 0
  have hd : PolyMem (evalReal42 z).d bd := bSubCoeff_mem hd4 h1
  exact ⟨hp', hc4, ht, hat, hv, hraw, ht6, hu_d, hv_d, hc6, hc4_, hc2, hc1, hc0, hd⟩

private theorem evalBall42Part2_sound (z : VecN 43) (b1 : BallPart1_42)
    (h1m : Part1Mem42 (evalReal42 z) b1) :
    StateMem42 (evalReal42 z) (evalBall42Part2 b1) := by
  unfold evalBall42Part2
  extract_lets bp bx bx2 bone blin_p bu_p bv_p bp_poly blin_q bu_q bv_q bz_poly bf_poly bg_poly bout_poly
  have h1 : PolyMem (1 : ℝ[X]) bone := by simpa using polyMem_power 0
  have hx : PolyMem (evalReal42 z).x bx := by simpa [evalReal42] using polyMem_power 1
  have hx2 : PolyMem (evalReal42 z).x2 bx2 := by simpa [evalReal42] using polyMem_power 2
  have hlin_p : PolyMem (evalReal42 z).lin_p blin_p :=
    bLin4_mem (h1m.hp 9 (by omega)) (h1m.hp 10 (by omega)) (h1m.hp 11 (by omega)) (h1m.hp 12 (by omega))
      hx hx2 h1m.hc4 h1m.ht6
  have hu_p : PolyMem (evalReal42 z).u_p bu_p := polyMem_add h1m.hd hlin_p
  have hv_p : PolyMem (evalReal42 z).v_p bv_p :=
    bLin4_mem (h1m.hp 13 (by omega)) (h1m.hp 14 (by omega)) (h1m.hp 15 (by omega)) (h1m.hp 16 (by omega))
      hx hx2 h1m.hc4 h1m.ht6
  have hp_poly : PolyMem (evalReal42 z).p_poly bp_poly := bDiffSq_mem hu_p hv_p
  have hlin_q : PolyMem (evalReal42 z).lin_q blin_q :=
    bLin4_mem (h1m.hp 17 (by omega)) (h1m.hp 18 (by omega)) (h1m.hp 19 (by omega)) (h1m.hp 20 (by omega))
      hx hx2 h1m.hc4 h1m.ht6
  have hu_q : PolyMem (evalReal42 z).u_q bu_q := polyMem_add h1m.hd hlin_q
  have hv_q : PolyMem (evalReal42 z).v_q bv_q :=
    bLin4_mem (h1m.hp 21 (by omega)) (h1m.hp 22 (by omega)) (h1m.hp 23 (by omega)) (h1m.hp 24 (by omega))
      hx hx2 h1m.hc4 h1m.ht6
  have hz_poly : PolyMem (evalReal42 z).z_poly bz_poly := by
    have hz_eq : (evalReal42 z).z_poly =
        (C 2 * (evalReal42 z).d + ((evalReal42 z).lin_q + (evalReal42 z).lin_p)) *
          ((evalReal42 z).lin_q - (evalReal42 z).lin_p) +
        rDiffSq (evalReal42 z).v_p (evalReal42 z).v_q :=
      z_poly_factored_raw (evalReal42 z).d (evalReal42 z).lin_p (evalReal42 z).v_p
        (evalReal42 z).lin_q (evalReal42 z).v_q
    rw [hz_eq]
    exact polyMem_add
      (polyMem_mul (polyMem_add (polyMem_C2_mul h1m.hd) (polyMem_add hlin_q hlin_p))
        (polyMem_sub hlin_q hlin_p))
      (bDiffSq_mem hv_p hv_q)
  have hf_poly : PolyMem (evalReal42 z).f_poly bf_poly :=
    polyMem_add (polyMem_add hp_poly (polyMem_scale (h1m.hp 25 (by omega)) hz_poly))
      (bLin6_mem (h1m.hp 27 (by omega)) (h1m.hp 28 (by omega)) (h1m.hp 29 (by omega)) (h1m.hp 30 (by omega))
        (h1m.hp 31 (by omega)) (h1m.hp 32 (by omega)) h1 hx hx2 h1m.hc4 h1m.ht6 h1m.hd)
  have hg_poly : PolyMem (evalReal42 z).g_poly bg_poly :=
    polyMem_add (polyMem_scale (h1m.hp 26 (by omega)) hz_poly)
      (bLin6_mem (h1m.hp 33 (by omega)) (h1m.hp 34 (by omega)) (h1m.hp 35 (by omega)) (h1m.hp 36 (by omega))
        (h1m.hp 37 (by omega)) (h1m.hp 38 (by omega)) h1 hx hx2 h1m.hc4 h1m.ht6 h1m.hd)
  have hout_poly : PolyMem (evalReal42 z).out_poly bout_poly :=
    polyMem_add (polyMem_mul hf_poly hg_poly)
      (bLin6_mem (h1m.hp 39 (by omega)) (h1m.hp 40 (by omega)) (h1m.hp 41 (by omega)) (h1m.hp 42 (by omega))
        (h1m.hp 43 (by omega)) (h1m.hp 44 (by omega)) h1 hx hx2 h1m.hc4 h1m.ht6 h1m.hd)
  exact ⟨h1m.hp, h1m.hc4, h1m.ht, h1m.hat_, h1m.hv, h1m.hraw, h1m.ht6, h1m.hu_d, h1m.hv_d,
    h1m.hc6, h1m.hc4_, h1m.hc2, h1m.hc1, h1m.hc0, h1m.hd,
    hlin_p, hu_p, hv_p, hp_poly, hlin_q, hu_q, hv_q, hz_poly, hf_poly, hg_poly, hout_poly⟩

theorem evalBall42From_sound (ps : List B224) (z : VecN 43)
    (hp : ∀ i < 45, B224.Mem ((evalReal42 z).p i) (bParam ps i)) :
    StateMem42 (evalReal42 z) (evalBall42From ps) :=
  evalBall42Part2_sound z (evalBall42Part1 ps) (evalBall42Part1_sound ps z hp)

theorem evalBall42_sound (rad : Nat) (z : VecN 43)
    (hz : ∀ k : Fin 43, |z k - z0_42 k| ≤ (rad : ℝ) / U224R) :
    StateMem42 (evalReal42 z) (evalBall42 rad) :=
  evalBall42From_sound (makeSeedBalls42 rad) z (bParam_makeSeedBalls42_mem rad z hz)

theorem evalCenterRes42_sound (i : Fin 43) :
    B224.Mem (seven42Map z0_42 i - yStar42 i) (pGet evalCenterRes42 i.val) := by
  have hst := evalBall42_sound 0 z0_42 (by intro k; simp)
  have hsub : PolyMem ((evalReal42 z0_42).out_poly - (X : ℝ[X]) ^ 42)
      (pSub (evalBall42 0).out_poly (pPower 42)) :=
    polyMem_sub hst.hout_poly (polyMem_power 42)
  have hmem := hsub i.val
  unfold evalCenterRes42
  rw [pGet_padTo43 _ i.val i.isLt]
  simpa [seven42Map, seven42Poly, yStar42, Polynomial.coeff_X_pow] using hmem

/-! ### 5. Analyticity & `PolyDiffAt` Soundness for `seven42Map` -/

private lemma polyAnalyticAt_param (i : Nat) (z : VecN 43) :
    PolyAnalyticAt 43 (fun w => C (param42 w i)) z := by
  unfold param42
  cases h : activePos42 i with
  | none => simpa [h] using polyAnalyticAt_const (C (seedParam42 i)) z
  | some k => simpa [h] using polyAnalyticAt_coord k z

private lemma polyAnalyticAt_coeffC {P : VecN 43 → ℝ[X]} {z : VecN 43}
    (hP : PolyAnalyticAt 43 P z) (d : Nat) :
    PolyAnalyticAt 43 (fun w => C ((P w).coeff d)) z := by
  intro k
  by_cases hk : k = 0
  · subst hk; simpa using hP d
  · have : (fun w => (C ((P w).coeff d)).coeff k) = fun _ => 0 := by
      funext w; simp [Polynomial.coeff_C, hk]
    rw [this]; exact analyticAt_const

private lemma polyAnalyticAt_linComb3 {c0 c1 c2 : VecN 43 → ℝ} {b0 b1 b2 : VecN 43 → ℝ[X]} {z : VecN 43}
    (hc0 : PolyAnalyticAt 43 (fun w => C (c0 w)) z)
    (hc1 : PolyAnalyticAt 43 (fun w => C (c1 w)) z)
    (hc2 : PolyAnalyticAt 43 (fun w => C (c2 w)) z)
    (hb0 : PolyAnalyticAt 43 b0 z) (hb1 : PolyAnalyticAt 43 b1 z) (hb2 : PolyAnalyticAt 43 b2 z) :
    PolyAnalyticAt 43 (fun w => linComb3 (c0 w) (c1 w) (c2 w) (b0 w) (b1 w) (b2 w)) z :=
  polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_mul hc0 hb0) (polyAnalyticAt_mul hc1 hb1))
    (polyAnalyticAt_mul hc2 hb2)

private lemma polyAnalyticAt_linComb4 {c0 c1 c2 c3 : VecN 43 → ℝ} {b0 b1 b2 b3 : VecN 43 → ℝ[X]} {z : VecN 43}
    (hc0 : PolyAnalyticAt 43 (fun w => C (c0 w)) z)
    (hc1 : PolyAnalyticAt 43 (fun w => C (c1 w)) z)
    (hc2 : PolyAnalyticAt 43 (fun w => C (c2 w)) z)
    (hc3 : PolyAnalyticAt 43 (fun w => C (c3 w)) z)
    (hb0 : PolyAnalyticAt 43 b0 z) (hb1 : PolyAnalyticAt 43 b1 z)
    (hb2 : PolyAnalyticAt 43 b2 z) (hb3 : PolyAnalyticAt 43 b3 z) :
    PolyAnalyticAt 43 (fun w => linComb4 (c0 w) (c1 w) (c2 w) (c3 w) (b0 w) (b1 w) (b2 w) (b3 w)) z :=
  polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_mul hc0 hb0) (polyAnalyticAt_mul hc1 hb1))
    (polyAnalyticAt_mul hc2 hb2)) (polyAnalyticAt_mul hc3 hb3)

private lemma polyAnalyticAt_linComb6 {c0 c1 c2 c3 c4 c5 : VecN 43 → ℝ}
    {b0 b1 b2 b3 b4 b5 : VecN 43 → ℝ[X]} {z : VecN 43}
    (hc0 : PolyAnalyticAt 43 (fun w => C (c0 w)) z)
    (hc1 : PolyAnalyticAt 43 (fun w => C (c1 w)) z)
    (hc2 : PolyAnalyticAt 43 (fun w => C (c2 w)) z)
    (hc3 : PolyAnalyticAt 43 (fun w => C (c3 w)) z)
    (hc4 : PolyAnalyticAt 43 (fun w => C (c4 w)) z)
    (hc5 : PolyAnalyticAt 43 (fun w => C (c5 w)) z)
    (hb0 : PolyAnalyticAt 43 b0 z) (hb1 : PolyAnalyticAt 43 b1 z) (hb2 : PolyAnalyticAt 43 b2 z)
    (hb3 : PolyAnalyticAt 43 b3 z) (hb4 : PolyAnalyticAt 43 b4 z) (hb5 : PolyAnalyticAt 43 b5 z) :
    PolyAnalyticAt 43 (fun w => linComb6 (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w)
      (b0 w) (b1 w) (b2 w) (b3 w) (b4 w) (b5 w)) z :=
  polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add (polyAnalyticAt_add
    (polyAnalyticAt_mul hc0 hb0) (polyAnalyticAt_mul hc1 hb1)) (polyAnalyticAt_mul hc2 hb2))
    (polyAnalyticAt_mul hc3 hb3)) (polyAnalyticAt_mul hc4 hb4)) (polyAnalyticAt_mul hc5 hb5)

theorem seven42Poly_analyticAt (z : VecN 43) : PolyAnalyticAt 43 seven42Poly z := by
  have hp : ∀ i, PolyAnalyticAt 43 (fun w => C ((evalReal42 w).p i)) z :=
    fun i => polyAnalyticAt_param i z
  have h1 : PolyAnalyticAt 43 (fun _ => (1 : ℝ[X])) z := polyAnalyticAt_const _ z
  have hx : PolyAnalyticAt 43 (fun w => (evalReal42 w).x) z := polyAnalyticAt_const _ z
  have hx2 : PolyAnalyticAt 43 (fun w => (evalReal42 w).x2) z := polyAnalyticAt_const _ z
  have hc4 : PolyAnalyticAt 43 (fun w => (evalReal42 w).c4) z :=
    polyAnalyticAt_mul hx2 (polyAnalyticAt_add hx2 (polyAnalyticAt_mul (hp 0) hx))
  have ht : PolyAnalyticAt 43 (fun w => C (evalReal42 w).t) z := by
    have : (fun w => C (evalReal42 w).t) = fun w => C ((evalReal42 w).p 1) - C ((evalReal42 w).p 0) := by
      funext w; simp [evalReal42]
    rw [this]; exact polyAnalyticAt_sub (hp 1) (hp 0)
  have hat : PolyAnalyticAt 43 (fun w => C (evalReal42 w).at_) z := by
    have : (fun w => C (evalReal42 w).at_) = fun w => C ((evalReal42 w).p 0) * C (evalReal42 w).t := by
      funext w; simp [evalReal42]
    rw [this]; exact polyAnalyticAt_mul (hp 0) ht
  have hv : PolyAnalyticAt 43 (fun w => C (evalReal42 w).v) z := by
    have : (fun w => C (evalReal42 w).v) = fun w => C ((evalReal42 w).p 2) + C ((evalReal42 w).p 0) * C (evalReal42 w).at_ := by
      funext w; simp [evalReal42]
    rw [this]; exact polyAnalyticAt_add (hp 2) (polyAnalyticAt_mul (hp 0) hat)
  have hraw : PolyAnalyticAt 43 (fun w => (evalReal42 w).raw) z :=
    polyAnalyticAt_mul (polyAnalyticAt_add hc4 (polyAnalyticAt_mul hv hx))
      (polyAnalyticAt_add hx2 (polyAnalyticAt_mul ht hx))
  have htv : PolyAnalyticAt 43 (fun w => C ((evalReal42 w).t * (evalReal42 w).v)) z := by
    have : (fun w => C ((evalReal42 w).t * (evalReal42 w).v)) = fun w => C (evalReal42 w).t * C (evalReal42 w).v := by
      funext w; simp
    rw [this]; exact polyAnalyticAt_mul ht hv
  have ht6 : PolyAnalyticAt 43 (fun w => (evalReal42 w).t6) z :=
    polyAnalyticAt_sub (polyAnalyticAt_sub hraw (polyAnalyticAt_mul hat hc4)) (polyAnalyticAt_mul htv hx2)
  have hud : PolyAnalyticAt 43 (fun w => (evalReal42 w).u_d) z :=
    polyAnalyticAt_add ht6 (polyAnalyticAt_linComb3 (hp 3) (hp 4) (hp 5) hx hx2 hc4)
  have hvd : PolyAnalyticAt 43 (fun w => (evalReal42 w).v_d) z :=
    polyAnalyticAt_linComb3 (hp 6) (hp 7) (hp 8) hx hx2 hc4
  have hdraw : PolyAnalyticAt 43 (fun w => (evalReal42 w).d_raw) z :=
    polyAnalyticAt_mul (polyAnalyticAt_sub hud hvd) (polyAnalyticAt_add hud hvd)
  have hd1 : PolyAnalyticAt 43 (fun w => (evalReal42 w).d1) z :=
    polyAnalyticAt_sub hdraw (polyAnalyticAt_mul (polyAnalyticAt_coeffC hdraw 6) ht6)
  have hd2 : PolyAnalyticAt 43 (fun w => (evalReal42 w).d2) z :=
    polyAnalyticAt_sub hd1 (polyAnalyticAt_mul (polyAnalyticAt_coeffC hd1 4) hc4)
  have hd3 : PolyAnalyticAt 43 (fun w => (evalReal42 w).d3) z :=
    polyAnalyticAt_sub hd2 (polyAnalyticAt_mul (polyAnalyticAt_coeffC hd2 2) hx2)
  have hd4 : PolyAnalyticAt 43 (fun w => (evalReal42 w).d4) z :=
    polyAnalyticAt_sub hd3 (polyAnalyticAt_mul (polyAnalyticAt_coeffC hd3 1) hx)
  have hd : PolyAnalyticAt 43 (fun w => (evalReal42 w).d) z :=
    polyAnalyticAt_sub hd4 (polyAnalyticAt_mul (polyAnalyticAt_coeffC hd4 0) h1)
  have hlp : PolyAnalyticAt 43 (fun w => (evalReal42 w).lin_p) z :=
    polyAnalyticAt_linComb4 (hp 9) (hp 10) (hp 11) (hp 12) hx hx2 hc4 ht6
  have hup : PolyAnalyticAt 43 (fun w => (evalReal42 w).u_p) z := polyAnalyticAt_add hd hlp
  have hvp : PolyAnalyticAt 43 (fun w => (evalReal42 w).v_p) z :=
    polyAnalyticAt_linComb4 (hp 13) (hp 14) (hp 15) (hp 16) hx hx2 hc4 ht6
  have hp_poly : PolyAnalyticAt 43 (fun w => (evalReal42 w).p_poly) z :=
    polyAnalyticAt_mul (polyAnalyticAt_sub hup hvp) (polyAnalyticAt_add hup hvp)
  have hlq : PolyAnalyticAt 43 (fun w => (evalReal42 w).lin_q) z :=
    polyAnalyticAt_linComb4 (hp 17) (hp 18) (hp 19) (hp 20) hx hx2 hc4 ht6
  have huq : PolyAnalyticAt 43 (fun w => (evalReal42 w).u_q) z := polyAnalyticAt_add hd hlq
  have hvq : PolyAnalyticAt 43 (fun w => (evalReal42 w).v_q) z :=
    polyAnalyticAt_linComb4 (hp 21) (hp 22) (hp 23) (hp 24) hx hx2 hc4 ht6
  have hq_poly : PolyAnalyticAt 43 (fun w => (evalReal42 w).q_poly) z :=
    polyAnalyticAt_mul (polyAnalyticAt_sub huq hvq) (polyAnalyticAt_add huq hvq)
  have hz_poly : PolyAnalyticAt 43 (fun w => (evalReal42 w).z_poly) z :=
    polyAnalyticAt_sub hq_poly hp_poly
  have hf_poly : PolyAnalyticAt 43 (fun w => (evalReal42 w).f_poly) z :=
    polyAnalyticAt_add (polyAnalyticAt_add hp_poly (polyAnalyticAt_mul (hp 25) hz_poly))
      (polyAnalyticAt_linComb6 (hp 27) (hp 28) (hp 29) (hp 30) (hp 31) (hp 32) h1 hx hx2 hc4 ht6 hd)
  have hg_poly : PolyAnalyticAt 43 (fun w => (evalReal42 w).g_poly) z :=
    polyAnalyticAt_add (polyAnalyticAt_mul (hp 26) hz_poly)
      (polyAnalyticAt_linComb6 (hp 33) (hp 34) (hp 35) (hp 36) (hp 37) (hp 38) h1 hx hx2 hc4 ht6 hd)
  exact polyAnalyticAt_add (polyAnalyticAt_mul hf_poly hg_poly)
    (polyAnalyticAt_linComb6 (hp 39) (hp 40) (hp 41) (hp 42) (hp 43) (hp 44) h1 hx hx2 hc4 ht6 hd)

theorem seven42Map_analyticAt (z : VecN 43) : AnalyticAt ℝ seven42Map z := by
  have h := seven42Poly_analyticAt z
  have heq : seven42Map = fun w => ∑ i : Fin 43, (seven42Map w i) • (Pi.single i (1 : ℝ) : VecN 43) := by
    funext w; ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    (h i.val).smul analyticAt_const

/-! ### 6. Directional Derivative `PolyDiffAt` Soundness -/

private lemma polyDiffAt_param (i : Nat) (z : VecN 43) :
    PolyDiffAt 43 (fun w => C (param42 w i)) z
      (fun k => C (if activeFullIdx42 k = i then (1 : ℝ) else 0)) := by
  unfold param42
  cases hpos : activePos42 i with
  | none =>
    have hne : ∀ k : Fin 43, activeFullIdx42 k ≠ i := by
      intro k heq
      have := (activePos42_eq_some_iff i k).mpr heq.symm
      rw [hpos] at this; cases this
    have h0 : (fun k : Fin 43 => C (if activeFullIdx42 k = i then (1 : ℝ) else 0)) = fun _ => 0 := by
      funext k; simp [hne k]
    rw [h0]; simpa [hpos] using polyDiffAt_const (C (seedParam42 i)) z
  | some k0 =>
    have heq0 : i = activeFullIdx42 k0 := (activePos42_eq_some_iff i k0).mp hpos
    have hfn : (fun k : Fin 43 => C (if activeFullIdx42 k = i then (1 : ℝ) else 0)) =
        fun k : Fin 43 => if k = k0 then (1 : ℝ[X]) else 0 := by
      funext k
      by_cases hk : k = k0
      · subst hk; simp [heq0]
      · have hne : activeFullIdx42 k ≠ i := by
          intro h
          have h1 := (activePos42_eq_some_iff i k).mpr h.symm
          rw [hpos] at h1; exact hk (Option.some.inj h1).symm
        simp [hk, hne]
    rw [hfn]; exact polyDiffAt_coord k0 z

private lemma polyDiffAt_coeffC {P : VecN 43 → ℝ[X]} {z : VecN 43} {dP : Fin 43 → ℝ[X]}
    (hP : PolyDiffAt 43 P z dP) (d : Nat) :
    PolyDiffAt 43 (fun w => C ((P w).coeff d)) z (fun k => C ((dP k).coeff d)) := by
  intro m
  by_cases hm : m = 0
  · subst hm; simpa using hP d
  · have hfn : (fun w => (C ((P w).coeff d)).coeff m) = fun _ => 0 := by
      funext w; simp [Polynomial.coeff_C, hm]
    have h0 : (∑ k : Fin 43, (C ((dP k).coeff d)).coeff m •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 43 => ℝ) k) = 0 := by
      simp [Polynomial.coeff_C, hm]
    rw [hfn, h0]; exact hasFDerivAt_const 0 z

private lemma polyDiffAt_congr_dP {P : VecN 43 → ℝ[X]} {z : VecN 43} {dP1 dP2 : Fin 43 → ℝ[X]}
    (h : PolyDiffAt 43 P z dP1) (heq : ∀ k, dP1 k = dP2 k) :
    PolyDiffAt 43 P z dP2 := by
  have : dP1 = dP2 := funext heq
  rwa [← this]

/-- Exact real directional derivative `dReal42 z k` matching `evalJacCol42` branch-by-branch. -/
noncomputable def dReal42 (z : VecN 43) (k : Fin 43) : ℝ[X] :=
  let st := evalReal42 z
  let idx := activeFullIdx42 k
  let dp : Nat → ℝ := fun i => if i = idx then 1 else 0
  let basis6 (j : Nat) : ℝ[X] :=
    match j with
    | 0 => 1 | 1 => st.x | 2 => st.x2 | 3 => st.c4 | 4 => st.t6 | _ => st.d
  let basis4 (j : Nat) : ℝ[X] :=
    match j with
    | 0 => st.x | 1 => st.x2 | 2 => st.c4 | _ => st.t6
  if idx ≥ 39 then basis6 (idx - 39)
  else if idx ≥ 33 then st.f_poly * basis6 (idx - 33)
  else if idx ≥ 27 then basis6 (idx - 27) * st.g_poly
  else if idx = 25 then st.z_poly * st.g_poly
  else if idx ≥ 17 then
    let dz :=
      if idx < 21 then (C 2 * st.u_q) * basis4 (idx - 17)
      else (C (-2) * st.v_q) * basis4 (idx - 21)
    let df := C (st.p 25) * dz
    let dg := C (st.p 26) * dz
    df * st.g_poly + st.f_poly * dg
  else if idx ≥ 9 then
    let dp_poly :=
      if idx < 13 then (C 2 * st.u_p) * basis4 (idx - 9)
      else (C (-2) * st.v_p) * basis4 (idx - 13)
    let df := C (1 - st.p 25) * dp_poly
    let dg := C (-st.p 26) * dp_poly
    df * st.g_poly + st.f_poly * dg
  else
    let dc4 := if idx = 0 then st.x2 * (C 1 * st.x) else 0
    let dt := dp 1 - dp 0
    let dat := dp 0 * st.t + st.p 0 * dt
    let dv := dp 2 + (dp 0 * st.at_ + st.p 0 * dat)
    let raw_a := st.c4 + C st.v * st.x
    let raw_b := st.x2 + C st.t * st.x
    let draw_a := dc4 + C dv * st.x
    let draw_b := C dt * st.x
    let draw := draw_a * raw_b + raw_a * draw_b
    let dt6 := draw - (C dat * st.c4 + C st.at_ * dc4) - C (dt * st.v + st.t * dv) * st.x2
    let dlin3 (s : Nat) :=
      C (dp s) * st.x + C (dp (s + 1)) * st.x2 + (C (dp (s + 2)) * st.c4 + C (st.p (s + 2)) * dc4)
    let du_d := dt6 + dlin3 3
    let dv_d := dlin3 6
    let dd_raw := (C 2 * st.u_d) * du_d - (C 2 * st.v_d) * dv_d
    let dc6 := dd_raw.coeff 6
    let dd1 := dd_raw - (C dc6 * st.t6 + C st.c6 * dt6)
    let dc4_ := dd1.coeff 4
    let dd2 := dd1 - (C dc4_ * st.c4 + C st.c4_ * dc4)
    let dc2 := dd2.coeff 2
    let dd3 := dd2 - C dc2 * st.x2
    let dc1 := dd3.coeff 1
    let dd4 := dd3 - C dc1 * st.x
    let dc0 := dd4.coeff 0
    let dd := dd4 - C dc0 * 1
    let dlin4 (s : Nat) :=
      C (dp s) * st.x + C (dp (s + 1)) * st.x2 +
      ((C (dp (s + 2)) * st.c4 + C (st.p (s + 2)) * dc4) +
       (C (dp (s + 3)) * st.t6 + C (st.p (s + 3)) * dt6))
    let dlin_p := dlin4 9
    let du_p := dd + dlin_p
    let dv_p := dlin4 13
    let dp_poly := (C 2 * st.u_p) * du_p - (C 2 * st.v_p) * dv_p
    let dlin_q := dlin4 17
    let dv_q := dlin4 21
    let s1 := C 2 * st.d + (st.lin_q + st.lin_p)
    let ds1 := C 2 * dd + (dlin_q + dlin_p)
    let s2 := st.lin_q - st.lin_p
    let ds2 := dlin_q - dlin_p
    let dz := (ds1 * s2 + s1 * ds2) + ((C 2 * st.v_p) * dv_p - (C 2 * st.v_q) * dv_q)
    let dlin6 (s : Nat) :=
      C (st.p (s + 3)) * dc4 + C (st.p (s + 4)) * dt6 + C (st.p (s + 5)) * dd
    let df := dp_poly + C (st.p 25) * dz + dlin6 27
    let dg := C (st.p 26) * dz + dlin6 33
    (df * st.g_poly + st.f_poly * dg) + dlin6 39

private lemma polyDiffAt_linComb3 {c0 c1 c2 : VecN 43 → ℝ} {b0 b1 b2 : VecN 43 → ℝ[X]}
    {dc0 dc1 dc2 : Fin 43 → ℝ} {db0 db1 db2 : Fin 43 → ℝ[X]} {z : VecN 43}
    (hc0 : PolyDiffAt 43 (fun w => C (c0 w)) z (fun k => C (dc0 k)))
    (hc1 : PolyDiffAt 43 (fun w => C (c1 w)) z (fun k => C (dc1 k)))
    (hc2 : PolyDiffAt 43 (fun w => C (c2 w)) z (fun k => C (dc2 k)))
    (hb0 : PolyDiffAt 43 b0 z db0) (hb1 : PolyDiffAt 43 b1 z db1) (hb2 : PolyDiffAt 43 b2 z db2) :
    PolyDiffAt 43 (fun w => linComb3 (c0 w) (c1 w) (c2 w) (b0 w) (b1 w) (b2 w)) z
      (fun k => (C (dc0 k) * b0 z + C (c0 z) * db0 k) +
                (C (dc1 k) * b1 z + C (c1 z) * db1 k) +
                (C (dc2 k) * b2 z + C (c2 z) * db2 k)) :=
  polyDiffAt_add (polyDiffAt_add (polyDiffAt_mul hc0 hb0) (polyDiffAt_mul hc1 hb1))
    (polyDiffAt_mul hc2 hb2)

private lemma polyDiffAt_linComb4 {c0 c1 c2 c3 : VecN 43 → ℝ} {b0 b1 b2 b3 : VecN 43 → ℝ[X]}
    {dc0 dc1 dc2 dc3 : Fin 43 → ℝ} {db0 db1 db2 db3 : Fin 43 → ℝ[X]} {z : VecN 43}
    (hc0 : PolyDiffAt 43 (fun w => C (c0 w)) z (fun k => C (dc0 k)))
    (hc1 : PolyDiffAt 43 (fun w => C (c1 w)) z (fun k => C (dc1 k)))
    (hc2 : PolyDiffAt 43 (fun w => C (c2 w)) z (fun k => C (dc2 k)))
    (hc3 : PolyDiffAt 43 (fun w => C (c3 w)) z (fun k => C (dc3 k)))
    (hb0 : PolyDiffAt 43 b0 z db0) (hb1 : PolyDiffAt 43 b1 z db1)
    (hb2 : PolyDiffAt 43 b2 z db2) (hb3 : PolyDiffAt 43 b3 z db3) :
    PolyDiffAt 43 (fun w => linComb4 (c0 w) (c1 w) (c2 w) (c3 w) (b0 w) (b1 w) (b2 w) (b3 w)) z
      (fun k => (C (dc0 k) * b0 z + C (c0 z) * db0 k) +
                (C (dc1 k) * b1 z + C (c1 z) * db1 k) +
                (C (dc2 k) * b2 z + C (c2 z) * db2 k) +
                (C (dc3 k) * b3 z + C (c3 z) * db3 k)) :=
  polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_mul hc0 hb0) (polyDiffAt_mul hc1 hb1))
    (polyDiffAt_mul hc2 hb2)) (polyDiffAt_mul hc3 hb3)

private lemma polyDiffAt_linComb6 {c0 c1 c2 c3 c4 c5 : VecN 43 → ℝ}
    {b0 b1 b2 b3 b4 b5 : VecN 43 → ℝ[X]}
    {dc0 dc1 dc2 dc3 dc4 dc5 : Fin 43 → ℝ} {db0 db1 db2 db3 db4 db5 : Fin 43 → ℝ[X]} {z : VecN 43}
    (hc0 : PolyDiffAt 43 (fun w => C (c0 w)) z (fun k => C (dc0 k)))
    (hc1 : PolyDiffAt 43 (fun w => C (c1 w)) z (fun k => C (dc1 k)))
    (hc2 : PolyDiffAt 43 (fun w => C (c2 w)) z (fun k => C (dc2 k)))
    (hc3 : PolyDiffAt 43 (fun w => C (c3 w)) z (fun k => C (dc3 k)))
    (hc4 : PolyDiffAt 43 (fun w => C (c4 w)) z (fun k => C (dc4 k)))
    (hc5 : PolyDiffAt 43 (fun w => C (c5 w)) z (fun k => C (dc5 k)))
    (hb0 : PolyDiffAt 43 b0 z db0) (hb1 : PolyDiffAt 43 b1 z db1) (hb2 : PolyDiffAt 43 b2 z db2)
    (hb3 : PolyDiffAt 43 b3 z db3) (hb4 : PolyDiffAt 43 b4 z db4) (hb5 : PolyDiffAt 43 b5 z db5) :
    PolyDiffAt 43 (fun w => linComb6 (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w)
      (b0 w) (b1 w) (b2 w) (b3 w) (b4 w) (b5 w)) z
      (fun k => (C (dc0 k) * b0 z + C (c0 z) * db0 k) +
                (C (dc1 k) * b1 z + C (c1 z) * db1 k) +
                (C (dc2 k) * b2 z + C (c2 z) * db2 k) +
                (C (dc3 k) * b3 z + C (c3 z) * db3 k) +
                (C (dc4 k) * b4 z + C (c4 z) * db4 k) +
                (C (dc5 k) * b5 z + C (c5 z) * db5 k)) :=
  polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add (polyDiffAt_add
    (polyDiffAt_mul hc0 hb0) (polyDiffAt_mul hc1 hb1)) (polyDiffAt_mul hc2 hb2))
    (polyDiffAt_mul hc3 hb3)) (polyDiffAt_mul hc4 hb4)) (polyDiffAt_mul hc5 hb5)

private lemma polyDiffAt_diffSq {u v : VecN 43 → ℝ[X]} {du dv : Fin 43 → ℝ[X]} {z : VecN 43}
    (hu : PolyDiffAt 43 u z du) (hv : PolyDiffAt 43 v z dv) :
    PolyDiffAt 43 (fun w => (u w - v w) * (u w + v w)) z
      (fun k => (C 2 * u z) * du k - (C 2 * v z) * dv k) := by
  refine polyDiffAt_congr_dP (polyDiffAt_mul (polyDiffAt_sub hu hv) (polyDiffAt_add hu hv)) fun k => ?_
  have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := by rw [map_ofNat]
  rw [h2]; ring

set_option maxHeartbeats 1600000 in
theorem seven42Poly_diffAt (z : VecN 43) :
    PolyDiffAt 43 seven42Poly z (dReal42 z) := by
  let st := evalReal42 z
  let dp : Nat → Fin 43 → ℝ := fun i k => if activeFullIdx42 k = i then 1 else 0
  have hp : ∀ i, PolyDiffAt 43 (fun w => C ((evalReal42 w).p i)) z (fun k => C (dp i k)) :=
    fun i => polyDiffAt_param i z
  have h1 : PolyDiffAt 43 (fun _ => (1 : ℝ[X])) z (fun _ => 0) := polyDiffAt_const _ z
  have hx : PolyDiffAt 43 (fun w => (evalReal42 w).x) z (fun _ => 0) := polyDiffAt_const _ z
  have hx2 : PolyDiffAt 43 (fun w => (evalReal42 w).x2) z (fun _ => 0) := polyDiffAt_const _ z
  let dc4 : Fin 43 → ℝ[X] := fun k => if activeFullIdx42 k = 0 then st.x2 * (C 1 * st.x) else 0
  have hc4 : PolyDiffAt 43 (fun w => (evalReal42 w).c4) z dc4 := by
    refine polyDiffAt_congr_dP
      (polyDiffAt_mul hx2 (polyDiffAt_add hx2 (polyDiffAt_mul (hp 0) hx))) fun k => ?_
    dsimp only [dc4, dp, st, evalReal42]
    split_ifs <;> simp
  let dt : Fin 43 → ℝ := fun k => dp 1 k - dp 0 k
  have ht : PolyDiffAt 43 (fun w => C (evalReal42 w).t) z (fun k => C (dt k)) := by
    have hfn : (fun w => C (evalReal42 w).t) = fun w => C ((evalReal42 w).p 1) - C ((evalReal42 w).p 0) := by
      funext w; simp [evalReal42]
    rw [hfn]
    refine polyDiffAt_congr_dP (polyDiffAt_sub (hp 1) (hp 0)) fun k => ?_
    simp [dt]
  let dat : Fin 43 → ℝ := fun k => dp 0 k * st.t + st.p 0 * dt k
  have hat : PolyDiffAt 43 (fun w => C (evalReal42 w).at_) z (fun k => C (dat k)) := by
    have hfn : (fun w => C (evalReal42 w).at_) = fun w => C ((evalReal42 w).p 0) * C (evalReal42 w).t := by
      funext w; simp [evalReal42]
    rw [hfn]
    refine polyDiffAt_congr_dP (polyDiffAt_mul (hp 0) ht) fun k => ?_
    simp [dat, st]
  let dv : Fin 43 → ℝ := fun k => dp 2 k + (dp 0 k * st.at_ + st.p 0 * dat k)
  have hv : PolyDiffAt 43 (fun w => C (evalReal42 w).v) z (fun k => C (dv k)) := by
    have hfn : (fun w => C (evalReal42 w).v) = fun w => C ((evalReal42 w).p 2) + C ((evalReal42 w).p 0) * C (evalReal42 w).at_ := by
      funext w; simp [evalReal42]
    rw [hfn]
    refine polyDiffAt_congr_dP (polyDiffAt_add (hp 2) (polyDiffAt_mul (hp 0) hat)) fun k => ?_
    simp [dv, st]
  let draw : Fin 43 → ℝ[X] := fun k =>
    (dc4 k + C (dv k) * st.x) * (st.x2 + C st.t * st.x) +
    (st.c4 + C st.v * st.x) * (C (dt k) * st.x)
  have hraw : PolyDiffAt 43 (fun w => (evalReal42 w).raw) z draw := by
    refine polyDiffAt_congr_dP
      (polyDiffAt_mul (polyDiffAt_add hc4 (polyDiffAt_mul hv hx))
        (polyDiffAt_add hx2 (polyDiffAt_mul ht hx))) fun k => ?_
    dsimp only [draw, st, evalReal42]; ring
  have htv : PolyDiffAt 43 (fun w => C ((evalReal42 w).t * (evalReal42 w).v)) z
      (fun k => C (dt k * st.v + st.t * dv k)) := by
    have hfn : (fun w => C ((evalReal42 w).t * (evalReal42 w).v)) = fun w => C (evalReal42 w).t * C (evalReal42 w).v := by
      funext w; simp
    rw [hfn]
    refine polyDiffAt_congr_dP (polyDiffAt_mul ht hv) fun k => ?_
    simp [st]
  let dt6 : Fin 43 → ℝ[X] := fun k =>
    draw k - (C (dat k) * st.c4 + C st.at_ * dc4 k) - C (dt k * st.v + st.t * dv k) * st.x2
  have ht6 : PolyDiffAt 43 (fun w => (evalReal42 w).t6) z dt6 := by
    refine polyDiffAt_congr_dP
      (polyDiffAt_sub (polyDiffAt_sub hraw (polyDiffAt_mul hat hc4)) (polyDiffAt_mul htv hx2)) fun k => ?_
    dsimp only [dt6, st, evalReal42]; ring
  let dlin3 (s : Nat) : Fin 43 → ℝ[X] := fun k =>
    C (dp s k) * st.x + C (dp (s + 1) k) * st.x2 + (C (dp (s + 2) k) * st.c4 + C (st.p (s + 2)) * dc4 k)
  have hlin3 : ∀ s, PolyDiffAt 43
      (fun w => linComb3 ((evalReal42 w).p s) ((evalReal42 w).p (s + 1)) ((evalReal42 w).p (s + 2))
        (evalReal42 w).x (evalReal42 w).x2 (evalReal42 w).c4) z (dlin3 s) := by
    intro s
    refine polyDiffAt_congr_dP (polyDiffAt_linComb3 (hp s) (hp (s + 1)) (hp (s + 2)) hx hx2 hc4) fun k => ?_
    dsimp only [dlin3, st]; ring
  let du_d : Fin 43 → ℝ[X] := fun k => dt6 k + dlin3 3 k
  have hud : PolyDiffAt 43 (fun w => (evalReal42 w).u_d) z du_d := polyDiffAt_add ht6 (hlin3 3)
  let dv_d : Fin 43 → ℝ[X] := dlin3 6
  have hvd : PolyDiffAt 43 (fun w => (evalReal42 w).v_d) z dv_d := hlin3 6
  let dd_raw : Fin 43 → ℝ[X] := fun k => (C 2 * st.u_d) * du_d k - (C 2 * st.v_d) * dv_d k
  have hdraw_d : PolyDiffAt 43 (fun w => (evalReal42 w).d_raw) z dd_raw := polyDiffAt_diffSq hud hvd
  let dd1 : Fin 43 → ℝ[X] := fun k => dd_raw k - (C ((dd_raw k).coeff 6) * st.t6 + C st.c6 * dt6 k)
  have hd1 : PolyDiffAt 43 (fun w => (evalReal42 w).d1) z dd1 :=
    polyDiffAt_sub hdraw_d (polyDiffAt_mul (polyDiffAt_coeffC hdraw_d 6) ht6)
  let dd2 : Fin 43 → ℝ[X] := fun k => dd1 k - (C ((dd1 k).coeff 4) * st.c4 + C st.c4_ * dc4 k)
  have hd2 : PolyDiffAt 43 (fun w => (evalReal42 w).d2) z dd2 :=
    polyDiffAt_sub hd1 (polyDiffAt_mul (polyDiffAt_coeffC hd1 4) hc4)
  let dd3 : Fin 43 → ℝ[X] := fun k => dd2 k - C ((dd2 k).coeff 2) * st.x2
  have hd3 : PolyDiffAt 43 (fun w => (evalReal42 w).d3) z dd3 := by
    refine polyDiffAt_congr_dP (polyDiffAt_sub hd2 (polyDiffAt_mul (polyDiffAt_coeffC hd2 2) hx2)) fun k => ?_
    dsimp only [dd3, st, evalReal42]; ring
  let dd4 : Fin 43 → ℝ[X] := fun k => dd3 k - C ((dd3 k).coeff 1) * st.x
  have hd4 : PolyDiffAt 43 (fun w => (evalReal42 w).d4) z dd4 := by
    refine polyDiffAt_congr_dP (polyDiffAt_sub hd3 (polyDiffAt_mul (polyDiffAt_coeffC hd3 1) hx)) fun k => ?_
    dsimp only [dd4, st, evalReal42]; ring
  let dd : Fin 43 → ℝ[X] := fun k => dd4 k - C ((dd4 k).coeff 0) * 1
  have hd : PolyDiffAt 43 (fun w => (evalReal42 w).d) z dd := by
    refine polyDiffAt_congr_dP (polyDiffAt_sub hd4 (polyDiffAt_mul (polyDiffAt_coeffC hd4 0) h1)) fun k => ?_
    dsimp only [dd, st, evalReal42]; ring
  let dlin4 (s : Nat) : Fin 43 → ℝ[X] := fun k =>
    C (dp s k) * st.x + C (dp (s + 1) k) * st.x2 +
    ((C (dp (s + 2) k) * st.c4 + C (st.p (s + 2)) * dc4 k) +
     (C (dp (s + 3) k) * st.t6 + C (st.p (s + 3)) * dt6 k))
  have hlin4 : ∀ s, PolyDiffAt 43
      (fun w => linComb4 ((evalReal42 w).p s) ((evalReal42 w).p (s + 1)) ((evalReal42 w).p (s + 2))
        ((evalReal42 w).p (s + 3)) (evalReal42 w).x (evalReal42 w).x2 (evalReal42 w).c4 (evalReal42 w).t6)
      z (dlin4 s) := by
    intro s
    refine polyDiffAt_congr_dP
      (polyDiffAt_linComb4 (hp s) (hp (s + 1)) (hp (s + 2)) (hp (s + 3)) hx hx2 hc4 ht6) fun k => ?_
    dsimp only [dlin4, st]; ring
  let dlin_p := dlin4 9
  let du_p : Fin 43 → ℝ[X] := fun k => dd k + dlin_p k
  let dv_p := dlin4 13
  have hup : PolyDiffAt 43 (fun w => (evalReal42 w).u_p) z du_p := polyDiffAt_add hd (hlin4 9)
  have hvp : PolyDiffAt 43 (fun w => (evalReal42 w).v_p) z dv_p := hlin4 13
  let dp_poly : Fin 43 → ℝ[X] := fun k => (C 2 * st.u_p) * du_p k - (C 2 * st.v_p) * dv_p k
  have hp_poly : PolyDiffAt 43 (fun w => (evalReal42 w).p_poly) z dp_poly := polyDiffAt_diffSq hup hvp
  let dlin_q := dlin4 17
  let du_q : Fin 43 → ℝ[X] := fun k => dd k + dlin_q k
  let dv_q := dlin4 21
  have huq : PolyDiffAt 43 (fun w => (evalReal42 w).u_q) z du_q := polyDiffAt_add hd (hlin4 17)
  have hvq : PolyDiffAt 43 (fun w => (evalReal42 w).v_q) z dv_q := hlin4 21
  let dq_poly : Fin 43 → ℝ[X] := fun k => (C 2 * st.u_q) * du_q k - (C 2 * st.v_q) * dv_q k
  have hq_poly : PolyDiffAt 43 (fun w => (evalReal42 w).q_poly) z dq_poly := polyDiffAt_diffSq huq hvq
  let dz : Fin 43 → ℝ[X] := fun k => dq_poly k - dp_poly k
  have hz_poly : PolyDiffAt 43 (fun w => (evalReal42 w).z_poly) z dz := polyDiffAt_sub hq_poly hp_poly
  let dlin6 (s : Nat) : Fin 43 → ℝ[X] := fun k =>
    C (dp s k) * 1 + C (dp (s + 1) k) * st.x + C (dp (s + 2) k) * st.x2 +
    (C (dp (s + 3) k) * st.c4 + C (st.p (s + 3)) * dc4 k) +
    (C (dp (s + 4) k) * st.t6 + C (st.p (s + 4)) * dt6 k) +
    (C (dp (s + 5) k) * st.d + C (st.p (s + 5)) * dd k)
  have hlin6 : ∀ s, PolyDiffAt 43
      (fun w => linComb6 ((evalReal42 w).p s) ((evalReal42 w).p (s + 1)) ((evalReal42 w).p (s + 2))
        ((evalReal42 w).p (s + 3)) ((evalReal42 w).p (s + 4)) ((evalReal42 w).p (s + 5))
        1 (evalReal42 w).x (evalReal42 w).x2 (evalReal42 w).c4 (evalReal42 w).t6 (evalReal42 w).d)
      z (dlin6 s) := by
    intro s
    refine polyDiffAt_congr_dP
      (polyDiffAt_linComb6 (hp s) (hp (s + 1)) (hp (s + 2)) (hp (s + 3)) (hp (s + 4)) (hp (s + 5))
        h1 hx hx2 hc4 ht6 hd) fun k => ?_
    dsimp only [dlin6, st]; ring
  let df : Fin 43 → ℝ[X] := fun k => dp_poly k + (C (dp 25 k) * st.z_poly + C (st.p 25) * dz k) + dlin6 27 k
  have hf_poly : PolyDiffAt 43 (fun w => (evalReal42 w).f_poly) z df :=
    polyDiffAt_add (polyDiffAt_add hp_poly (polyDiffAt_mul (hp 25) hz_poly)) (hlin6 27)
  let dg : Fin 43 → ℝ[X] := fun k => (C (dp 26 k) * st.z_poly + C (st.p 26) * dz k) + dlin6 33 k
  have hg_poly : PolyDiffAt 43 (fun w => (evalReal42 w).g_poly) z dg :=
    polyDiffAt_add (polyDiffAt_mul (hp 26) hz_poly) (hlin6 33)
  have hout : PolyDiffAt 43 seven42Poly z (fun k => (df k * st.g_poly + st.f_poly * dg k) + dlin6 39 k) :=
    polyDiffAt_add (polyDiffAt_mul hf_poly hg_poly) (hlin6 39)
  refine polyDiffAt_congr_dP hout fun k => ?_
  have hidx_ne8 : activeFullIdx42 k ≠ 8 := by unfold activeFullIdx42; split_ifs <;> omega
  have hidx_ne26 : activeFullIdx42 k ≠ 26 := by unfold activeFullIdx42; split_ifs <;> omega
  have hidx_lt45 : activeFullIdx42 k < 45 := by unfold activeFullIdx42; split_ifs <;> omega
  -- Case split on idx = activeFullIdx42 k (all 43 finite cases collapse by ring/simp)
  by_cases hge9 : activeFullIdx42 k ≥ 9
  · -- For idx ≥ 9: dc4 = dt = dat = dv = draw = dt6 = dd = 0!
    have hdc4 : dc4 k = 0 := by dsimp [dc4]; split_ifs <;> [omega; rfl]
    have hdp_lt9 : ∀ i < 9, dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
    have hdt : dt k = 0 := by simp [dt, hdp_lt9 1 (by omega), hdp_lt9 0 (by omega)]
    have hdat : dat k = 0 := by simp [dat, hdp_lt9 0 (by omega), hdt]
    have hdv : dv k = 0 := by simp [dv, hdp_lt9 2 (by omega), hdp_lt9 0 (by omega), hdat]
    have hdraw0 : draw k = 0 := by simp [draw, hdc4, hdv, hdt]
    have hdt6 : dt6 k = 0 := by simp [dt6, hdraw0, hdat, hdc4, hdt, hdv]
    have hdlin3_3 : dlin3 3 k = 0 := by
      simp [dlin3, hdp_lt9 3 (by omega), hdp_lt9 4 (by omega), hdp_lt9 5 (by omega), hdc4]
    have hdlin3_6 : dlin3 6 k = 0 := by
      simp [dlin3, hdp_lt9 6 (by omega), hdp_lt9 7 (by omega), hdp_lt9 8 (by omega), hdc4]
    have hdu_d : du_d k = 0 := by simp [du_d, hdt6, hdlin3_3]
    have hdv_d : dv_d k = 0 := hdlin3_6
    have hdd_raw : dd_raw k = 0 := by simp [dd_raw, hdu_d, hdv_d]
    have hdd1 : dd1 k = 0 := by simp [dd1, hdd_raw, hdt6]
    have hdd2 : dd2 k = 0 := by simp [dd2, hdd1, hdc4]
    have hdd3 : dd3 k = 0 := by simp [dd3, hdd2]
    have hdd4 : dd4 k = 0 := by simp [dd4, hdd3]
    have hdd : dd k = 0 := by simp [dd, hdd4]
    have hdp26 : dp 26 k = 0 := by dsimp [dp]; split_ifs <;> [exact absurd ‹_› hidx_ne26; rfl]
    unfold dReal42
    by_cases h39 : activeFullIdx42 k ≥ 39
    · have hdp_lt39 : ∀ i < 39, dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
      have hdlp : dlin_p k = 0 := by
        simp [dlin_p, dlin4, hdp_lt39 9 (by omega), hdp_lt39 10 (by omega), hdp_lt39 11 (by omega),
          hdp_lt39 12 (by omega), hdc4, hdt6]
      have hdvp : dv_p k = 0 := by
        simp [dv_p, dlin4, hdp_lt39 13 (by omega), hdp_lt39 14 (by omega), hdp_lt39 15 (by omega),
          hdp_lt39 16 (by omega), hdc4, hdt6]
      have hdlq : dlin_q k = 0 := by
        simp [dlin_q, dlin4, hdp_lt39 17 (by omega), hdp_lt39 18 (by omega), hdp_lt39 19 (by omega),
          hdp_lt39 20 (by omega), hdc4, hdt6]
      have hdvq : dv_q k = 0 := by
        simp [dv_q, dlin4, hdp_lt39 21 (by omega), hdp_lt39 22 (by omega), hdp_lt39 23 (by omega),
          hdp_lt39 24 (by omega), hdc4, hdt6]
      have hdp_p : dp_poly k = 0 := by simp [dp_poly, du_p, hdd, hdlp, hdvp]
      have hdq_p : dq_poly k = 0 := by simp [dq_poly, du_q, hdd, hdlq, hdvq]
      have hdz0 : dz k = 0 := by simp [dz, hdp_p, hdq_p]
      have hd27 : dlin6 27 k = 0 := by
        simp [dlin6, hdp_lt39 27 (by omega), hdp_lt39 28 (by omega), hdp_lt39 29 (by omega),
          hdp_lt39 30 (by omega), hdp_lt39 31 (by omega), hdp_lt39 32 (by omega), hdc4, hdt6, hdd]
      have hd33 : dlin6 33 k = 0 := by
        simp [dlin6, hdp_lt39 33 (by omega), hdp_lt39 34 (by omega), hdp_lt39 35 (by omega),
          hdp_lt39 36 (by omega), hdp_lt39 37 (by omega), hdp_lt39 38 (by omega), hdc4, hdt6, hdd]
      have hdf0 : df k = 0 := by simp [df, hdp_p, hdp_lt39 25 (by omega), hdz0, hd27]
      have hdg0 : dg k = 0 := by simp [dg, hdp26, hdz0, hd33]
      simp only [h39, ↓reduceIte, hdf0, hdg0, zero_mul, mul_zero, add_zero, zero_add]
      dsimp only [dlin6, dp, st]
      simp only [hdc4, hdt6, hdd, mul_zero, add_zero]
      have hcases : activeFullIdx42 k = 39 ∨ activeFullIdx42 k = 40 ∨ activeFullIdx42 k = 41 ∨
          activeFullIdx42 k = 42 ∨ activeFullIdx42 k = 43 ∨ activeFullIdx42 k = 44 := by omega
      rcases hcases with h | h | h | h | h | h <;> simp [h]
    · by_cases h33 : activeFullIdx42 k ≥ 33
      · have hdp_ne : ∀ i, i < 33 ∨ i ≥ 39 → dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
        have hdlp : dlin_p k = 0 := by
          simp [dlin_p, dlin4, hdp_ne 9 (by omega), hdp_ne 10 (by omega), hdp_ne 11 (by omega),
            hdp_ne 12 (by omega), hdc4, hdt6]
        have hdvp : dv_p k = 0 := by
          simp [dv_p, dlin4, hdp_ne 13 (by omega), hdp_ne 14 (by omega), hdp_ne 15 (by omega),
            hdp_ne 16 (by omega), hdc4, hdt6]
        have hdlq : dlin_q k = 0 := by
          simp [dlin_q, dlin4, hdp_ne 17 (by omega), hdp_ne 18 (by omega), hdp_ne 19 (by omega),
            hdp_ne 20 (by omega), hdc4, hdt6]
        have hdvq : dv_q k = 0 := by
          simp [dv_q, dlin4, hdp_ne 21 (by omega), hdp_ne 22 (by omega), hdp_ne 23 (by omega),
            hdp_ne 24 (by omega), hdc4, hdt6]
        have hdp_p : dp_poly k = 0 := by simp [dp_poly, du_p, hdd, hdlp, hdvp]
        have hdq_p : dq_poly k = 0 := by simp [dq_poly, du_q, hdd, hdlq, hdvq]
        have hdz0 : dz k = 0 := by simp [dz, hdp_p, hdq_p]
        have hd27 : dlin6 27 k = 0 := by
          simp [dlin6, hdp_ne 27 (by omega), hdp_ne 28 (by omega), hdp_ne 29 (by omega),
            hdp_ne 30 (by omega), hdp_ne 31 (by omega), hdp_ne 32 (by omega), hdc4, hdt6, hdd]
        have hd39 : dlin6 39 k = 0 := by
          simp [dlin6, hdp_ne 39 (by omega), hdp_ne 40 (by omega), hdp_ne 41 (by omega),
            hdp_ne 42 (by omega), hdp_ne 43 (by omega), hdp_ne 44 (by omega), hdc4, hdt6, hdd]
        have hdf0 : df k = 0 := by simp [df, hdp_p, hdp_ne 25 (by omega), hdz0, hd27]
        simp only [h39, h33, ↓reduceIte, hdf0, hd39, zero_mul, zero_add, add_zero, dg, hdp26, hdz0]
        dsimp only [dlin6, dp, st]
        simp only [hdc4, hdt6, hdd, mul_zero, add_zero]
        have hcases : activeFullIdx42 k = 33 ∨ activeFullIdx42 k = 34 ∨ activeFullIdx42 k = 35 ∨
            activeFullIdx42 k = 36 ∨ activeFullIdx42 k = 37 ∨ activeFullIdx42 k = 38 := by omega
        rcases hcases with h | h | h | h | h | h <;> simp [h]
      · by_cases h27 : activeFullIdx42 k ≥ 27
        · have hdp_ne : ∀ i, i < 27 ∨ i ≥ 33 → dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
          have hdlp : dlin_p k = 0 := by
            simp [dlin_p, dlin4, hdp_ne 9 (by omega), hdp_ne 10 (by omega), hdp_ne 11 (by omega),
              hdp_ne 12 (by omega), hdc4, hdt6]
          have hdvp : dv_p k = 0 := by
            simp [dv_p, dlin4, hdp_ne 13 (by omega), hdp_ne 14 (by omega), hdp_ne 15 (by omega),
              hdp_ne 16 (by omega), hdc4, hdt6]
          have hdlq : dlin_q k = 0 := by
            simp [dlin_q, dlin4, hdp_ne 17 (by omega), hdp_ne 18 (by omega), hdp_ne 19 (by omega),
              hdp_ne 20 (by omega), hdc4, hdt6]
          have hdvq : dv_q k = 0 := by
            simp [dv_q, dlin4, hdp_ne 21 (by omega), hdp_ne 22 (by omega), hdp_ne 23 (by omega),
              hdp_ne 24 (by omega), hdc4, hdt6]
          have hdp_p : dp_poly k = 0 := by simp [dp_poly, du_p, hdd, hdlp, hdvp]
          have hdq_p : dq_poly k = 0 := by simp [dq_poly, du_q, hdd, hdlq, hdvq]
          have hdz0 : dz k = 0 := by simp [dz, hdp_p, hdq_p]
          have hd33 : dlin6 33 k = 0 := by
            simp [dlin6, hdp_ne 33 (by omega), hdp_ne 34 (by omega), hdp_ne 35 (by omega),
              hdp_ne 36 (by omega), hdp_ne 37 (by omega), hdp_ne 38 (by omega), hdc4, hdt6, hdd]
          have hd39 : dlin6 39 k = 0 := by
            simp [dlin6, hdp_ne 39 (by omega), hdp_ne 40 (by omega), hdp_ne 41 (by omega),
              hdp_ne 42 (by omega), hdp_ne 43 (by omega), hdp_ne 44 (by omega), hdc4, hdt6, hdd]
          have hdg0 : dg k = 0 := by simp [dg, hdp26, hdz0, hd33]
          simp only [h39, h33, h27, ↓reduceIte, hdg0, hd39, mul_zero, add_zero, df, hdp_p, hdp_ne 25 (by omega), hdz0]
          dsimp only [dlin6, dp, st]
          simp only [hdc4, hdt6, hdd, mul_zero, add_zero]
          have hcases : activeFullIdx42 k = 27 ∨ activeFullIdx42 k = 28 ∨ activeFullIdx42 k = 29 ∨
              activeFullIdx42 k = 30 ∨ activeFullIdx42 k = 31 ∨ activeFullIdx42 k = 32 := by omega
          rcases hcases with h | h | h | h | h | h <;> simp [h]
        · by_cases h25 : activeFullIdx42 k = 25
          · have hdp_ne : ∀ i, i ≠ 25 → dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
            have hdlp : dlin_p k = 0 := by
              simp [dlin_p, dlin4, hdp_ne 9 (by omega), hdp_ne 10 (by omega), hdp_ne 11 (by omega),
                hdp_ne 12 (by omega), hdc4, hdt6]
            have hdvp : dv_p k = 0 := by
              simp [dv_p, dlin4, hdp_ne 13 (by omega), hdp_ne 14 (by omega), hdp_ne 15 (by omega),
                hdp_ne 16 (by omega), hdc4, hdt6]
            have hdlq : dlin_q k = 0 := by
              simp [dlin_q, dlin4, hdp_ne 17 (by omega), hdp_ne 18 (by omega), hdp_ne 19 (by omega),
                hdp_ne 20 (by omega), hdc4, hdt6]
            have hdvq : dv_q k = 0 := by
              simp [dv_q, dlin4, hdp_ne 21 (by omega), hdp_ne 22 (by omega), hdp_ne 23 (by omega),
                hdp_ne 24 (by omega), hdc4, hdt6]
            have hdp_p : dp_poly k = 0 := by simp [dp_poly, du_p, hdd, hdlp, hdvp]
            have hdq_p : dq_poly k = 0 := by simp [dq_poly, du_q, hdd, hdlq, hdvq]
            have hdz0 : dz k = 0 := by simp [dz, hdp_p, hdq_p]
            have hd27 : dlin6 27 k = 0 := by
              simp [dlin6, hdp_ne 27 (by omega), hdp_ne 28 (by omega), hdp_ne 29 (by omega),
                hdp_ne 30 (by omega), hdp_ne 31 (by omega), hdp_ne 32 (by omega), hdc4, hdt6, hdd]
            have hd33 : dlin6 33 k = 0 := by
              simp [dlin6, hdp_ne 33 (by omega), hdp_ne 34 (by omega), hdp_ne 35 (by omega),
                hdp_ne 36 (by omega), hdp_ne 37 (by omega), hdp_ne 38 (by omega), hdc4, hdt6, hdd]
            have hd39 : dlin6 39 k = 0 := by
              simp [dlin6, hdp_ne 39 (by omega), hdp_ne 40 (by omega), hdp_ne 41 (by omega),
                hdp_ne 42 (by omega), hdp_ne 43 (by omega), hdp_ne 44 (by omega), hdc4, hdt6, hdd]
            have hdg0 : dg k = 0 := by simp [dg, hdp26, hdz0, hd33]
            have hdp25 : dp 25 k = 1 := by simp [dp, h25]
            simp only [h25, ↓reduceIte, hdg0, hd39, df, hdp_p, hdp25, hdz0, hd27]
            simp [st]
          · by_cases h17 : activeFullIdx42 k ≥ 17
            · have hdp_ne : ∀ i, i < 17 ∨ i ≥ 25 → dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
              have hdlp : dlin_p k = 0 := by
                simp [dlin_p, dlin4, hdp_ne 9 (by omega), hdp_ne 10 (by omega), hdp_ne 11 (by omega),
                  hdp_ne 12 (by omega), hdc4, hdt6]
              have hdvp : dv_p k = 0 := by
                simp [dv_p, dlin4, hdp_ne 13 (by omega), hdp_ne 14 (by omega), hdp_ne 15 (by omega),
                  hdp_ne 16 (by omega), hdc4, hdt6]
              have hdp_p : dp_poly k = 0 := by simp [dp_poly, du_p, hdd, hdlp, hdvp]
              have hd27 : dlin6 27 k = 0 := by
                simp [dlin6, hdp_ne 27 (by omega), hdp_ne 28 (by omega), hdp_ne 29 (by omega),
                  hdp_ne 30 (by omega), hdp_ne 31 (by omega), hdp_ne 32 (by omega), hdc4, hdt6, hdd]
              have hd33 : dlin6 33 k = 0 := by
                simp [dlin6, hdp_ne 33 (by omega), hdp_ne 34 (by omega), hdp_ne 35 (by omega),
                  hdp_ne 36 (by omega), hdp_ne 37 (by omega), hdp_ne 38 (by omega), hdc4, hdt6, hdd]
              have hd39 : dlin6 39 k = 0 := by
                simp [dlin6, hdp_ne 39 (by omega), hdp_ne 40 (by omega), hdp_ne 41 (by omega),
                  hdp_ne 42 (by omega), hdp_ne 43 (by omega), hdp_ne 44 (by omega), hdc4, hdt6, hdd]
              simp only [h39, h33, h27, h25, h17, ↓reduceIte, hd39, add_zero, df, dg, hdp_p,
                hdp_ne 25 (by omega), hdp26, hd27, hd33, dz, zero_add, zero_mul, sub_zero, map_zero]
              have hdz_eq : dq_poly k =
                  if activeFullIdx42 k < 21 then (C 2 * st.u_q) * (match activeFullIdx42 k - 17 with
                    | 0 => st.x | 1 => st.x2 | 2 => st.c4 | _ => st.t6)
                  else (C (-2) * st.v_q) * (match activeFullIdx42 k - 21 with
                    | 0 => st.x | 1 => st.x2 | 2 => st.c4 | _ => st.t6) := by
                dsimp only [dq_poly, du_q, dlin_q, dv_q, dlin4, dp]
                simp only [hdd, hdc4, hdt6, zero_add, mul_zero, add_zero]
                have hcases : activeFullIdx42 k = 17 ∨ activeFullIdx42 k = 18 ∨ activeFullIdx42 k = 19 ∨
                    activeFullIdx42 k = 20 ∨ activeFullIdx42 k = 21 ∨ activeFullIdx42 k = 22 ∨
                    activeFullIdx42 k = 23 ∨ activeFullIdx42 k = 24 := by omega
                rcases hcases with h | h | h | h | h | h | h | h <;> simp [h]
              rw [hdz_eq]
            · -- 9 ≤ idx ≤ 16
              have hdp_ne : ∀ i, i < 9 ∨ i ≥ 17 → dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
              have hdlq : dlin_q k = 0 := by
                simp [dlin_q, dlin4, hdp_ne 17 (by omega), hdp_ne 18 (by omega), hdp_ne 19 (by omega),
                  hdp_ne 20 (by omega), hdc4, hdt6]
              have hdvq : dv_q k = 0 := by
                simp [dv_q, dlin4, hdp_ne 21 (by omega), hdp_ne 22 (by omega), hdp_ne 23 (by omega),
                  hdp_ne 24 (by omega), hdc4, hdt6]
              have hdq_p : dq_poly k = 0 := by simp [dq_poly, du_q, hdd, hdlq, hdvq]
              have hd27 : dlin6 27 k = 0 := by
                simp [dlin6, hdp_ne 27 (by omega), hdp_ne 28 (by omega), hdp_ne 29 (by omega),
                  hdp_ne 30 (by omega), hdp_ne 31 (by omega), hdp_ne 32 (by omega), hdc4, hdt6, hdd]
              have hd33 : dlin6 33 k = 0 := by
                simp [dlin6, hdp_ne 33 (by omega), hdp_ne 34 (by omega), hdp_ne 35 (by omega),
                  hdp_ne 36 (by omega), hdp_ne 37 (by omega), hdp_ne 38 (by omega), hdc4, hdt6, hdd]
              have hd39 : dlin6 39 k = 0 := by
                simp [dlin6, hdp_ne 39 (by omega), hdp_ne 40 (by omega), hdp_ne 41 (by omega),
                  hdp_ne 42 (by omega), hdp_ne 43 (by omega), hdp_ne 44 (by omega), hdc4, hdt6, hdd]
              simp only [h39, h33, h27, h25, h17, hge9, ↓reduceIte, hd39, add_zero, df, dg, hdq_p,
                hdp_ne 25 (by omega), hdp26, hd27, hd33, dz, zero_sub, zero_add, zero_mul, map_zero]
              have hdp_eq : dp_poly k =
                  if activeFullIdx42 k < 13 then (C 2 * st.u_p) * (match activeFullIdx42 k - 9 with
                    | 0 => st.x | 1 => st.x2 | 2 => st.c4 | _ => st.t6)
                  else (C (-2) * st.v_p) * (match activeFullIdx42 k - 13 with
                    | 0 => st.x | 1 => st.x2 | 2 => st.c4 | _ => st.t6) := by
                dsimp only [dp_poly, du_p, dlin_p, dv_p, dlin4, dp]
                simp only [hdd, hdc4, hdt6, zero_add, mul_zero, add_zero]
                have hcases : activeFullIdx42 k = 9 ∨ activeFullIdx42 k = 10 ∨ activeFullIdx42 k = 11 ∨
                    activeFullIdx42 k = 12 ∨ activeFullIdx42 k = 13 ∨ activeFullIdx42 k = 14 ∨
                    activeFullIdx42 k = 15 ∨ activeFullIdx42 k = 16 := by omega
                rcases hcases with h | h | h | h | h | h | h | h <;> simp [h]
              rw [hdp_eq]
              simp only [map_sub, map_one, map_neg]
              ring
  · -- idx < 9 (so idx ∈ 0..7): all dp i k = 0 for i ≥ 9
    have hdp_ge9 : ∀ i ≥ 9, dp i k = 0 := fun i hi => by dsimp [dp]; split_ifs <;> [omega; rfl]
    have h39 : ¬ activeFullIdx42 k ≥ 39 := by omega
    have h33 : ¬ activeFullIdx42 k ≥ 33 := by omega
    have h27 : ¬ activeFullIdx42 k ≥ 27 := by omega
    have h25 : activeFullIdx42 k ≠ 25 := by omega
    have h17 : ¬ activeFullIdx42 k ≥ 17 := by omega
    unfold dReal42
    rw [ite_eq_right_iff.mpr (fun h => absurd h h39),
        ite_eq_right_iff.mpr (fun h => absurd h h33),
        ite_eq_right_iff.mpr (fun h => absurd h h27),
        ite_eq_right_iff.mpr (fun h => absurd h h25),
        ite_eq_right_iff.mpr (fun h => absurd h h17),
        ite_eq_right_iff.mpr (fun h => absurd h hge9)]
    have hdz_eq : dz k =
        ((C 2 * dd k + (dlin_q k + dlin_p k)) * (st.lin_q - st.lin_p) +
         (C 2 * st.d + (st.lin_q + st.lin_p)) * (dlin_q k - dlin_p k)) +
        ((C 2 * st.v_p) * dv_p k - (C 2 * st.v_q) * dv_q k) := by
      dsimp only [dz, dq_poly, dp_poly, du_q, du_p, st, evalReal42]
      have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := by rw [map_ofNat]
      rw [h2]; ring
    have hd27 : dlin6 27 k = C (st.p 30) * dc4 k + C (st.p 31) * dt6 k + C (st.p 32) * dd k := by
      simp [dlin6, hdp_ge9 27 (by omega), hdp_ge9 28 (by omega), hdp_ge9 29 (by omega),
        hdp_ge9 30 (by omega), hdp_ge9 31 (by omega), hdp_ge9 32 (by omega)]
    have hd33 : dlin6 33 k = C (st.p 36) * dc4 k + C (st.p 37) * dt6 k + C (st.p 38) * dd k := by
      simp [dlin6, hdp_ge9 33 (by omega), hdp_ge9 34 (by omega), hdp_ge9 35 (by omega),
        hdp_ge9 36 (by omega), hdp_ge9 37 (by omega), hdp_ge9 38 (by omega)]
    have hd39 : dlin6 39 k = C (st.p 42) * dc4 k + C (st.p 43) * dt6 k + C (st.p 44) * dd k := by
      simp [dlin6, hdp_ge9 39 (by omega), hdp_ge9 40 (by omega), hdp_ge9 41 (by omega),
        hdp_ge9 42 (by omega), hdp_ge9 43 (by omega), hdp_ge9 44 (by omega)]
    have hdp_eq_dp : ∀ i, dp i k = if i = activeFullIdx42 k then (1 : ℝ) else 0 := by
      intro i; dsimp [dp]; by_cases h : activeFullIdx42 k = i
      · subst h; simp
      · simp [h, Ne.symm h]
    let dp' : Nat → ℝ := fun i => if i = activeFullIdx42 k then 1 else 0
    let dc4' := if activeFullIdx42 k = 0 then st.x2 * (C 1 * st.x) else 0
    let dt' := dp' 1 - dp' 0
    let dat' := dp' 0 * st.t + st.p 0 * dt'
    let dv' := dp' 2 + (dp' 0 * st.at_ + st.p 0 * dat')
    let raw_a' := st.c4 + C st.v * st.x
    let raw_b' := st.x2 + C st.t * st.x
    let draw_a' := dc4' + C dv' * st.x
    let draw_b' := C dt' * st.x
    let draw' := draw_a' * raw_b' + raw_a' * draw_b'
    let dt6' := draw' - (C dat' * st.c4 + C st.at_ * dc4') - C (dt' * st.v + st.t * dv') * st.x2
    let dlin3' (s : Nat) :=
      C (dp' s) * st.x + C (dp' (s + 1)) * st.x2 + (C (dp' (s + 2)) * st.c4 + C (st.p (s + 2)) * dc4')
    let du_d' := dt6' + dlin3' 3
    let dv_d' := dlin3' 6
    let dd_raw' := (C 2 * st.u_d) * du_d' - (C 2 * st.v_d) * dv_d'
    let dc6' := dd_raw'.coeff 6
    let dd1' := dd_raw' - (C dc6' * st.t6 + C st.c6 * dt6')
    let dc4_' := dd1'.coeff 4
    let dd2' := dd1' - (C dc4_' * st.c4 + C st.c4_ * dc4')
    let dc2' := dd2'.coeff 2
    let dd3' := dd2' - C dc2' * st.x2
    let dc1' := dd3'.coeff 1
    let dd4' := dd3' - C dc1' * st.x
    let dc0' := dd4'.coeff 0
    let dd' := dd4' - C dc0' * 1
    let dlin4' (s : Nat) :=
      C (dp' s) * st.x + C (dp' (s + 1)) * st.x2 +
      ((C (dp' (s + 2)) * st.c4 + C (st.p (s + 2)) * dc4') +
       (C (dp' (s + 3)) * st.t6 + C (st.p (s + 3)) * dt6'))
    let dlin_p' := dlin4' 9
    let du_p' := dd' + dlin_p'
    let dv_p' := dlin4' 13
    let dp_poly' := (C 2 * st.u_p) * du_p' - (C 2 * st.v_p) * dv_p'
    let dlin_q' := dlin4' 17
    let dv_q' := dlin4' 21
    let s1' := C 2 * st.d + (st.lin_q + st.lin_p)
    let ds1' := C 2 * dd' + (dlin_q' + dlin_p')
    let s2' := st.lin_q - st.lin_p
    let ds2' := dlin_q' - dlin_p'
    let dz' := (ds1' * s2' + s1' * ds2') + ((C 2 * st.v_p) * dv_p' - (C 2 * st.v_q) * dv_q')
    let dlin6' (s : Nat) :=
      C (st.p (s + 3)) * dc4' + C (st.p (s + 4)) * dt6' + C (st.p (s + 5)) * dd'
    let df' := dp_poly' + C (st.p 25) * dz' + dlin6' 27
    let dg' := C (st.p 26) * dz' + dlin6' 33
    have eq_dc4 : dc4 k = dc4' := rfl
    have eq_dt : dt k = dt' := by dsimp only [dt, dt', dp']; rw [hdp_eq_dp 1, hdp_eq_dp 0]
    have eq_dat : dat k = dat' := by dsimp only [dat, dat', dp']; rw [hdp_eq_dp 0, eq_dt]
    have eq_dv : dv k = dv' := by dsimp only [dv, dv', dp']; rw [hdp_eq_dp 2, hdp_eq_dp 0, eq_dat]
    have eq_draw : draw k = draw' := by dsimp only [draw, draw', draw_a', draw_b', raw_a', raw_b']; rw [eq_dc4, eq_dv, eq_dt]
    have eq_dt6 : dt6 k = dt6' := by dsimp only [dt6, dt6']; rw [eq_draw, eq_dat, eq_dc4, eq_dt, eq_dv]
    have eq_dlin3 : ∀ s, dlin3 s k = dlin3' s := fun s => by
      dsimp only [dlin3, dlin3', dp']; rw [hdp_eq_dp s, hdp_eq_dp (s + 1), hdp_eq_dp (s + 2), eq_dc4]
    have eq_du_d : du_d k = du_d' := by dsimp only [du_d, du_d']; rw [eq_dt6, eq_dlin3 3]
    have eq_dv_d : dv_d k = dv_d' := eq_dlin3 6
    have eq_dd_raw : dd_raw k = dd_raw' := by dsimp only [dd_raw, dd_raw']; rw [eq_du_d, eq_dv_d]
    have eq_dd1 : dd1 k = dd1' := by dsimp only [dd1, dd1', dc6']; rw [eq_dd_raw, eq_dt6]
    have eq_dd2 : dd2 k = dd2' := by dsimp only [dd2, dd2', dc4_']; rw [eq_dd1, eq_dc4]
    have eq_dd3 : dd3 k = dd3' := by dsimp only [dd3, dd3', dc2']; rw [eq_dd2]
    have eq_dd4 : dd4 k = dd4' := by dsimp only [dd4, dd4', dc1']; rw [eq_dd3]
    have eq_dd : dd k = dd' := by dsimp only [dd, dd', dc0']; rw [eq_dd4]
    have eq_dlin4 : ∀ s, dlin4 s k = dlin4' s := fun s => by
      dsimp only [dlin4, dlin4', dp']
      rw [hdp_eq_dp s, hdp_eq_dp (s + 1), hdp_eq_dp (s + 2), hdp_eq_dp (s + 3), eq_dc4, eq_dt6]
    have eq_dlin_p : dlin_p k = dlin_p' := eq_dlin4 9
    have eq_du_p : du_p k = du_p' := by dsimp only [du_p, du_p']; rw [eq_dd, eq_dlin_p]
    have eq_dv_p : dv_p k = dv_p' := eq_dlin4 13
    have eq_dp_poly : dp_poly k = dp_poly' := by dsimp only [dp_poly, dp_poly']; rw [eq_du_p, eq_dv_p]
    have eq_dlin_q : dlin_q k = dlin_q' := eq_dlin4 17
    have eq_dv_q : dv_q k = dv_q' := eq_dlin4 21
    have eq_dz : dz k = dz' := by
      rw [hdz_eq]; dsimp only [dz', ds1', s2', s1', ds2']
      rw [eq_dd, eq_dlin_q, eq_dlin_p, eq_dv_p, eq_dv_q]
    have eq_d27 : dlin6 27 k = dlin6' 27 := by rw [hd27]; dsimp only [dlin6']; rw [eq_dc4, eq_dt6, eq_dd]
    have eq_d33 : dlin6 33 k = dlin6' 33 := by rw [hd33]; dsimp only [dlin6']; rw [eq_dc4, eq_dt6, eq_dd]
    have eq_d39 : dlin6 39 k = dlin6' 39 := by rw [hd39]; dsimp only [dlin6']; rw [eq_dc4, eq_dt6, eq_dd]
    have eq_df : df k = df' := by
      dsimp only [df, df']
      rw [hdp_ge9 25 (by omega), map_zero, zero_mul, zero_add, eq_dp_poly, eq_dz, eq_d27]
    have eq_dg : dg k = dg' := by
      dsimp only [dg, dg']
      rw [hdp_ge9 26 (by omega), map_zero, zero_mul, zero_add, eq_dz, eq_d33]
    rw [eq_df, eq_dg, eq_d39]

set_option maxHeartbeats 1200000 in
/-- Membership of `dReal42 z k` in `evalJacCol42 b (activeFullIdx42 k)`. -/
theorem evalJacCol42_sound {z : VecN 43} {b : BallState42}
    (hst : StateMem42 (evalReal42 z) b) (k : Fin 43) (p : Fin 43) :
    B224.Mem ((dReal42 z k).coeff p.val) (pGet (evalJacCol42 b (activeFullIdx42 k)) p.val) := by
  unfold evalJacCol42
  rw [pGet_padTo43 _ p.val p.isLt]
  suffices h : PolyMem (dReal42 z k) _ from h p.val
  have h1 : PolyMem (1 : ℝ[X]) (pPower 0) := by simpa using polyMem_power 0
  have hx : PolyMem (evalReal42 z).x (pPower 1) := by simpa [evalReal42] using polyMem_power 1
  have hx2 : PolyMem (evalReal42 z).x2 (pPower 2) := by simpa [evalReal42] using polyMem_power 2
  have hb6 : ∀ j, PolyMem
      (match j with
        | 0 => (1 : ℝ[X]) | 1 => (evalReal42 z).x | 2 => (evalReal42 z).x2
        | 3 => (evalReal42 z).c4 | 4 => (evalReal42 z).t6 | _ => (evalReal42 z).d)
      (match j with
        | 0 => pPower 0 | 1 => pPower 1 | 2 => pPower 2
        | 3 => b.c4 | 4 => b.t6 | _ => b.d) := by
    intro j; match j with
    | 0 => exact h1 | 1 => exact hx | 2 => exact hx2
    | 3 => exact hst.hc4 | 4 => exact hst.ht6 | _ + 5 => exact hst.hd
  have hb4 : ∀ j, PolyMem
      (match j with
        | 0 => (evalReal42 z).x | 1 => (evalReal42 z).x2
        | 2 => (evalReal42 z).c4 | _ => (evalReal42 z).t6)
      (match j with
        | 0 => pPower 1 | 1 => pPower 2 | 2 => b.c4 | _ => b.t6) := by
    intro j; match j with
    | 0 => exact hx | 1 => exact hx2 | 2 => exact hst.hc4 | _ + 3 => exact hst.ht6
  unfold dReal42
  by_cases h39 : activeFullIdx42 k ≥ 39
  · simp only [h39, ↓reduceIte]; exact hb6 _
  · by_cases h33 : activeFullIdx42 k ≥ 33
    · simp only [h39, h33, ↓reduceIte]; exact polyMem_mul hst.hf_poly (hb6 _)
    · by_cases h27 : activeFullIdx42 k ≥ 27
      · simp only [h39, h33, h27, ↓reduceIte]; exact polyMem_mul (hb6 _) hst.hg_poly
      · by_cases h25 : activeFullIdx42 k = 25
        · simp only [h25, beq_self_eq_true, ↓reduceIte]
          exact polyMem_mul hst.hz_poly hst.hg_poly
        · have h25b : (activeFullIdx42 k == 25) = false := beq_false_of_ne h25
          by_cases h17 : activeFullIdx42 k ≥ 17
          · simp only [h39, h33, h27, h25, h25b, h17, Bool.false_eq_true, ↓reduceIte]
            have hdz : PolyMem
                (if activeFullIdx42 k < 21 then (C 2 * (evalReal42 z).u_q) * (match activeFullIdx42 k - 17 with
                    | 0 => (evalReal42 z).x | 1 => (evalReal42 z).x2 | 2 => (evalReal42 z).c4 | _ => (evalReal42 z).t6)
                  else (C (-2) * (evalReal42 z).v_q) * (match activeFullIdx42 k - 21 with
                    | 0 => (evalReal42 z).x | 1 => (evalReal42 z).x2 | 2 => (evalReal42 z).c4 | _ => (evalReal42 z).t6))
                (if activeFullIdx42 k < 21 then pMul (pScaleInt 2 b.u_q) (match activeFullIdx42 k - 17 with
                    | 0 => pPower 1 | 1 => pPower 2 | 2 => b.c4 | _ => b.t6)
                  else pMul (pScaleInt (-2) b.v_q) (match activeFullIdx42 k - 21 with
                    | 0 => pPower 1 | 1 => pPower 2 | 2 => b.c4 | _ => b.t6)) := by
              split_ifs
              · exact polyMem_mul (polyMem_C2_mul hst.hu_q) (hb4 _)
              · exact polyMem_mul (polyMem_Cm2_mul hst.hv_q) (hb4 _)
            exact polyMem_add
              (polyMem_mul (polyMem_scale (hst.hp 25 (by omega)) hdz) hst.hg_poly)
              (polyMem_mul hst.hf_poly (polyMem_scale (hst.hp 26 (by omega)) hdz))
          · by_cases h9 : activeFullIdx42 k ≥ 9
            · simp only [h39, h33, h27, h25, h25b, h17, h9, Bool.false_eq_true, ↓reduceIte]
              have hdp_p : PolyMem
                  (if activeFullIdx42 k < 13 then (C 2 * (evalReal42 z).u_p) * (match activeFullIdx42 k - 9 with
                      | 0 => (evalReal42 z).x | 1 => (evalReal42 z).x2 | 2 => (evalReal42 z).c4 | _ => (evalReal42 z).t6)
                    else (C (-2) * (evalReal42 z).v_p) * (match activeFullIdx42 k - 13 with
                      | 0 => (evalReal42 z).x | 1 => (evalReal42 z).x2 | 2 => (evalReal42 z).c4 | _ => (evalReal42 z).t6))
                  (if activeFullIdx42 k < 13 then pMul (pScaleInt 2 b.u_p) (match activeFullIdx42 k - 9 with
                      | 0 => pPower 1 | 1 => pPower 2 | 2 => b.c4 | _ => b.t6)
                    else pMul (pScaleInt (-2) b.v_p) (match activeFullIdx42 k - 13 with
                      | 0 => pPower 1 | 1 => pPower 2 | 2 => b.c4 | _ => b.t6)) := by
                split_ifs
                · exact polyMem_mul (polyMem_C2_mul hst.hu_p) (hb4 _)
                · exact polyMem_mul (polyMem_Cm2_mul hst.hv_p) (hb4 _)
              exact polyMem_add
                (polyMem_mul (polyMem_scale (bSub_mem bOne_mem (hst.hp 25 (by omega))) hdp_p) hst.hg_poly)
                (polyMem_mul hst.hf_poly (polyMem_scale (bNeg_mem (hst.hp 26 (by omega))) hdp_p))
            · simp only [h39, h33, h27, h25, h25b, h17, h9, Bool.false_eq_true, ↓reduceIte]
              have hdp : ∀ i, B224.Mem (if i = activeFullIdx42 k then (1 : ℝ) else 0)
                  (if i == activeFullIdx42 k then bOne else bZero) := by
                intro i; by_cases h : i = activeFullIdx42 k
                · subst h; simp [bOne_mem]
                · simp [h, beq_false_of_ne h, bZero_mem]
              have hdc4 : PolyMem (if activeFullIdx42 k = 0 then (evalReal42 z).x2 * (C 1 * (evalReal42 z).x) else 0)
                  (if activeFullIdx42 k == 0 then pMul (pPower 2) (pScale bOne (pPower 1)) else []) := by
                by_cases h0 : activeFullIdx42 k = 0
                · simp only [h0, beq_self_eq_true, ↓reduceIte]
                  exact polyMem_mul hx2 (polyMem_scale bOne_mem hx)
                · simp only [h0, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
                  exact polyMem_zero
              have hdt := bSub_mem (hdp 1) (hdp 0)
              have hdat := bAdd_mem (bMul_mem (hdp 0) hst.ht) (bMul_mem (hst.hp 0 (by omega)) hdt)
              have hdv := bAdd_mem (hdp 2) (bAdd_mem (bMul_mem (hdp 0) hst.hat) (bMul_mem (hst.hp 0 (by omega)) hdat))
              have hraw_a := polyMem_add hst.hc4 (polyMem_scale hst.hv hx)
              have hraw_b := polyMem_add hx2 (polyMem_scale hst.ht hx)
              have hdraw_a := polyMem_add hdc4 (polyMem_scale hdv hx)
              have hdraw_b := polyMem_scale hdt hx
              have hdraw := polyMem_add (polyMem_mul hdraw_a hraw_b) (polyMem_mul hraw_a hdraw_b)
              have hdt6 := polyMem_sub
                (polyMem_sub hdraw (polyMem_add (polyMem_scale hdat hst.hc4) (polyMem_scale hst.hat hdc4)))
                (polyMem_scale (bAdd_mem (bMul_mem hdt hst.hv) (bMul_mem hst.ht hdv)) hx2)
              have hdlin3 : ∀ s, s + 2 < 45 → PolyMem _ _ := fun s hs =>
                polyMem_add (polyMem_add (polyMem_scale (hdp s) hx) (polyMem_scale (hdp (s + 1)) hx2))
                  (polyMem_add (polyMem_scale (hdp (s + 2)) hst.hc4) (polyMem_scale (hst.hp (s + 2) hs) hdc4))
              have hdu_d := polyMem_add hdt6 (hdlin3 3 (by omega))
              have hdv_d := hdlin3 6 (by omega)
              have hdd_raw := polyMem_sub
                (polyMem_mul (polyMem_C2_mul hst.hu_d) hdu_d)
                (polyMem_mul (polyMem_C2_mul hst.hv_d) hdv_d)
              have hdd1 := polyMem_sub hdd_raw
                (polyMem_add (polyMem_scale (hdd_raw 6) hst.ht6) (polyMem_scale hst.hc6 hdt6))
              have hdd2 := polyMem_sub hdd1
                (polyMem_add (polyMem_scale (hdd1 4) hst.hc4) (polyMem_scale hst.hc4_ hdc4))
              have hdd3 := polyMem_sub hdd2 (polyMem_scale (hdd2 2) hx2)
              have hdd4 := polyMem_sub hdd3 (polyMem_scale (hdd3 1) hx)
              have hdd := polyMem_sub hdd4 (polyMem_scale (hdd4 0) h1)
              have hdlin4 : ∀ s, s + 3 < 45 → PolyMem _ _ := fun s hs =>
                polyMem_add (polyMem_add (polyMem_scale (hdp s) hx) (polyMem_scale (hdp (s + 1)) hx2))
                  (polyMem_add
                    (polyMem_add (polyMem_scale (hdp (s + 2)) hst.hc4) (polyMem_scale (hst.hp (s + 2) (by omega)) hdc4))
                    (polyMem_add (polyMem_scale (hdp (s + 3)) hst.ht6) (polyMem_scale (hst.hp (s + 3) hs) hdt6)))
              have hdlin_p := hdlin4 9 (by omega)
              have hdu_p := polyMem_add hdd hdlin_p
              have hdv_p := hdlin4 13 (by omega)
              have hdp_poly := polyMem_sub
                (polyMem_mul (polyMem_C2_mul hst.hu_p) hdu_p)
                (polyMem_mul (polyMem_C2_mul hst.hv_p) hdv_p)
              have hdlin_q := hdlin4 17 (by omega)
              have hdv_q := hdlin4 21 (by omega)
              have hs1 := polyMem_add (polyMem_C2_mul hst.hd) (polyMem_add hst.hlin_q hst.hlin_p)
              have hds1 := polyMem_add (polyMem_C2_mul hdd) (polyMem_add hdlin_q hdlin_p)
              have hs2 := polyMem_sub hst.hlin_q hst.hlin_p
              have hds2 := polyMem_sub hdlin_q hdlin_p
              have hdz := polyMem_add
                (polyMem_add (polyMem_mul hds1 hs2) (polyMem_mul hs1 hds2))
                (polyMem_sub
                  (polyMem_mul (polyMem_C2_mul hst.hv_p) hdv_p)
                  (polyMem_mul (polyMem_C2_mul hst.hv_q) hdv_q))
              have hdlin6 : ∀ s, s + 5 < 45 → PolyMem _ _ := fun s hs =>
                polyMem_add (polyMem_add (polyMem_scale (hst.hp (s + 3) (by omega)) hdc4)
                  (polyMem_scale (hst.hp (s + 4) (by omega)) hdt6))
                  (polyMem_scale (hst.hp (s + 5) hs) hdd)
              have hdf := polyMem_add (polyMem_add hdp_poly (polyMem_scale (hst.hp 25 (by omega)) hdz))
                (hdlin6 27 (by omega))
              have hdg := polyMem_add (polyMem_scale (hst.hp 26 (by omega)) hdz) (hdlin6 33 (by omega))
              exact polyMem_add (polyMem_add (polyMem_mul hdf hst.hg_poly) (polyMem_mul hst.hf_poly hdg))
                (hdlin6 39 (by omega))

theorem evalBoxJac42_sound (z : VecN 43) (hz : ∀ i : Fin 43, |z i - z0_42 i| ≤ R42)
    (k p : Fin 43) :
    B224.Mem ((fderiv ℝ seven42Map z (Pi.single k 1)) p)
      (pGet (evalJacCol42 evalBoxState42 (activeFullIdx42 k)) p.val) := by
  have hrad : (boxRad42 : ℝ) / U224R = R42 := by
    unfold boxRad42 U224R R42
    norm_num
  have hst := evalBall42_sound boxRad42 z (fun i => by rw [hrad]; exact hz i)
  have hfderiv := fderiv_single_of_polyDiffAt (seven42Poly_diffAt z) (fun i : Fin 43 => i.val) (fun _ => 0) k p
  have hmap : (fun w (i : Fin 43) => (seven42Poly w).coeff i.val - (0 : ℝ)) = seven42Map := by
    funext w i; simp [seven42Map]
  rw [hmap] at hfderiv
  rw [hfderiv]
  exact evalJacCol42_sound hst k p

end Soundness

end Ch6Upper.Seven42
