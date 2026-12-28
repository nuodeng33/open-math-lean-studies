module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic
public import Ch6Upper.BoxAnalyticInverse

/-!
# Shared `2^224` Dyadic Ball & Polynomial Arithmetic (`dyadic_chart.py`)

Provides kernel-reducible `2^224`-denominator midpoint-radius ball arithmetic (`B224`),
polynomial operations over `B224`, exact `U224^2` unrounded dot products (`dotIntB224`),
and complete real-analysis soundness lemmas connecting `B224` enclosures to `ℝ` and
`Ch6Upper.BoxInverse.weighted_box_analytic_inverse`.
-/

@[expose] public section
set_option maxRecDepth 20000

namespace Ch6Upper.Dyadic224

def U224 : Int := (2 : Int) ^ 224
def U224Sq : Int := U224 * U224

/-- Closed dyadic interval `[c - r, c + r] / 2^224`. -/
structure B224 where
  c : Int
  r : Int
  deriving DecidableEq

def bZero : B224 := ⟨0, 0⟩
def bOne : B224 := ⟨U224, 0⟩
def bPoint (c : Int) : B224 := ⟨c, 0⟩

def bIsZero (a : B224) : Bool := (a.c == 0) && (a.r == 0)
def bIsOne (a : B224) : Bool := (a.c == U224) && (a.r == 0)

def bNeg (a : B224) : B224 := ⟨-a.c, a.r⟩
def bAdd (a b : B224) : B224 := ⟨a.c + b.c, a.r + b.r⟩
def bSub (a b : B224) : B224 := ⟨a.c - b.c, a.r + b.r⟩

def bMul (a b : B224) : B224 :=
  cond (bIsZero a || bIsZero b) bZero
    (cond (bIsOne a) b
      (cond (bIsOne b) a
        (let prod := a.c * b.c
         let m := prod / U224
         let e0 := prod % U224
         let e := e0 + (a.c.natAbs : Int) * b.r + (b.c.natAbs : Int) * a.r + a.r * b.r
         ⟨m, (e + U224 - 1) / U224⟩)))

def bBound (a : B224) : Int := (a.c.natAbs : Int) + a.r

def bScaleInt (k : Int) (a : B224) : B224 := ⟨k * a.c, (k.natAbs : Int) * a.r⟩

/-! ### Polynomial Operations over `B224` -/

def pGet : List B224 → Nat → B224
  | [], _ => bZero
  | x :: _, 0 => x
  | _ :: xs, k + 1 => pGet xs k

def pPower : Nat → List B224
  | 0 => [bOne]
  | k + 1 => bZero :: pPower k

def pNeg (p : List B224) : List B224 := p.map bNeg

def pAdd : List B224 → List B224 → List B224
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => bAdd x y :: pAdd xs ys

def pSub (a b : List B224) : List B224 := pAdd a (pNeg b)

def pScale (s : B224) (p : List B224) : List B224 :=
  cond (bIsZero s) [] (cond (bIsOne s) p (p.map (bMul s)))

def pScaleInt (k : Int) (p : List B224) : List B224 :=
  cond (k == 0) [] (cond (k == 1) p (p.map (bScaleInt k)))

def pMul : List B224 → List B224 → List B224
  | [], _ => []
  | [x], ys => pScale x ys
  | x :: xs, ys => pAdd (pScale x ys) (bZero :: pMul xs ys)

def pLinear : List B224 → List (List B224) → List B224
  | [], _ => []
  | _, [] => []
  | w :: ws, p :: ps => pAdd (pScale w p) (pLinear ws ps)

/-! ### Exact Unrounded `U224^2` Dot Products & Matrix Bounds -/

def dotIntB224 : List Int → List B224 → Int × Int → Int × Int
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, b :: bs, acc =>
    Prod.casesOn acc fun cc rr =>
    dotIntB224 as bs (cc + a * b.c, rr + (a.natAbs : Int) * b.r)

def rowAbsSumInt (row : List Int) : Int :=
  row.foldl (fun acc x => acc + (x.natAbs : Int)) 0

/-- Exact `U224^2`-scaled row residual bound `|(A * f)_i| ≤ (|c| + r) / U224^2`. -/
def rowResidualBoundSq (aRow : List Int) (fVec : List B224) : Int :=
  Prod.casesOn (dotIntB224 aRow fVec (0, 0)) fun c r => (c.natAbs : Int) + r

/-- Exact `U224^2`-scaled unweighted defect bound on row `i` given `jacCols` (each column is a list of `n` `B224`s). -/
def rowDefectBoundSq (rowIdx : Nat) (aRow : List Int) (jacCols : List (List B224)) : Int :=
  let rec go : Nat → List (List B224) → Int → Int
    | _, [], acc => acc
    | colIdx, col :: cols, acc =>
      let entry := Prod.casesOn (dotIntB224 aRow col (0, 0)) fun c r =>
        let target : Int := cond (rowIdx == colIdx) U224Sq 0
        ((target - c).natAbs : Int) + r
      go (colIdx + 1) cols (acc + entry)
  go 0 jacCols 0

/-- Exact `U224^2`-scaled weighted defect bound on row `i` with integer weights `wt` (scaled by any common unit). -/
def rowWeightedDefectBoundSq (rowIdx : Nat) (aRow : List Int)
    (jacCols : List (List B224)) (wt : List Int) : Int :=
  let rec go : Nat → List (List B224) → List Int → Int → Int
    | _, [], _, acc => acc
    | _, _, [], acc => acc
    | colIdx, col :: cols, w :: ws, acc =>
      let entry := Prod.casesOn (dotIntB224 aRow col (0, 0)) fun c r =>
        let target : Int := cond (rowIdx == colIdx) U224Sq 0
        (((target - c).natAbs : Int) + r) * w
      go (colIdx + 1) cols ws (acc + entry)
  go 0 jacCols wt 0

/-! ### Real-Analysis Soundness of `B224` -/

noncomputable def U224R : ℝ := ((2 : ℝ) ^ (224 : ℕ))

lemma U224R_pos : (0 : ℝ) < U224R := by
  unfold U224R; positivity

lemma U224_cast : (U224 : ℝ) = U224R := by
  unfold U224 U224R; norm_num

lemma U224Sq_cast : (U224Sq : ℝ) = U224R * U224R := by
  unfold U224Sq; push_cast; rw [U224_cast]

/-- Real membership `x ∈ [b.c - b.r, b.c + b.r] / 2^224`. -/
def B224.Mem (x : ℝ) (b : B224) : Prop :=
  |x - (b.c : ℝ) / U224R| ≤ (b.r : ℝ) / U224R

lemma B224.mem_nonneg_r {x : ℝ} {b : B224} (h : b.Mem x) : (0 : ℝ) ≤ (b.r : ℝ) := by
  have h1 : (0 : ℝ) ≤ (b.r : ℝ) / U224R := le_trans (abs_nonneg _) h
  exact (div_nonneg_iff.mp h1).elim (fun ⟨hr, _⟩ => hr) (fun ⟨_, hu⟩ => absurd U224R_pos (not_lt.mpr hu))

lemma bZero_mem : bZero.Mem 0 := by
  simp [B224.Mem, bZero]

lemma bOne_mem : bOne.Mem 1 := by
  simp [B224.Mem, bOne, U224_cast, div_self (ne_of_gt U224R_pos)]

lemma bPoint_mem (c : Int) : (bPoint c).Mem ((c : ℝ) / U224R) := by
  simp [B224.Mem, bPoint]

lemma bNeg_mem {x : ℝ} {a : B224} (ha : a.Mem x) : (bNeg a).Mem (-x) := by
  unfold B224.Mem bNeg at *
  have h1 : -x - ((-a.c : Int) : ℝ) / U224R = -(x - (a.c : ℝ) / U224R) := by push_cast; ring
  rw [h1, abs_neg]
  exact ha

lemma bAdd_mem {x y : ℝ} {a b : B224} (ha : a.Mem x) (hb : b.Mem y) :
    (bAdd a b).Mem (x + y) := by
  unfold B224.Mem bAdd at *
  push_cast
  have h1 : x + y - ((a.c : ℝ) + (b.c : ℝ)) / U224R =
      (x - (a.c : ℝ) / U224R) + (y - (b.c : ℝ) / U224R) := by ring
  rw [h1, add_div]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma bSub_mem {x y : ℝ} {a b : B224} (ha : a.Mem x) (hb : b.Mem y) :
    (bSub a b).Mem (x - y) := by
  have h := bAdd_mem ha (bNeg_mem hb)
  simpa [sub_eq_add_neg, bSub, bAdd, bNeg] using h

lemma bScaleInt_mem {x : ℝ} {a : B224} (k : Int) (ha : a.Mem x) :
    (bScaleInt k a).Mem ((k : ℝ) * x) := by
  unfold B224.Mem bScaleInt at *
  push_cast
  have h1 : (k : ℝ) * x - (k : ℝ) * (a.c : ℝ) / U224R = (k : ℝ) * (x - (a.c : ℝ) / U224R) := by ring
  rw [h1, abs_mul, mul_div_assoc]

  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

lemma bBound_spec {x : ℝ} {a : B224} (ha : a.Mem x) :
    |x| ≤ (bBound a : ℝ) / U224R := by
  unfold B224.Mem at ha
  unfold bBound
  push_cast
  rw [add_div]
  have htri : |x| ≤ |x - (a.c : ℝ) / U224R| + |(a.c : ℝ) / U224R| := by
    have := abs_add_le (x - (a.c : ℝ) / U224R) ((a.c : ℝ) / U224R)
    simpa using this
  have hdiv : |(a.c : ℝ) / U224R| = |(a.c : ℝ)| / U224R := by
    rw [abs_div, abs_of_pos U224R_pos]
  linarith

lemma bMul_mem {x y : ℝ} {a b : B224} (ha : a.Mem x) (hb : b.Mem y) :
    (bMul a b).Mem (x * y) := by
  unfold bMul
  by_cases hz : (bIsZero a || bIsZero b) = true
  · rw [hz]; dsimp [cond]
    rcases Bool.or_eq_true_iff.mp hz with hza | hzb
    · simp only [bIsZero, Bool.and_eq_true, beq_iff_eq] at hza
      have hx0 : x = 0 := by
        unfold B224.Mem at ha; rw [hza.1, hza.2] at ha; simp at ha; exact ha
      rw [hx0, zero_mul]; exact bZero_mem
    · simp only [bIsZero, Bool.and_eq_true, beq_iff_eq] at hzb
      have hy0 : y = 0 := by
        unfold B224.Mem at hb; rw [hzb.1, hzb.2] at hb; simp at hb; exact hb
      rw [hy0, mul_zero]; exact bZero_mem
  · simp only [Bool.not_eq_true] at hz; rw [hz]; dsimp [cond]
    by_cases ho1 : bIsOne a = true
    · rw [ho1]; dsimp [cond]
      simp only [bIsOne, Bool.and_eq_true, beq_iff_eq] at ho1
      have hx1 : x = 1 := by
        unfold B224.Mem at ha
        rw [ho1.1, ho1.2, U224_cast, div_self (ne_of_gt U224R_pos)] at ha
        simp [sub_eq_zero] at ha; exact ha
      rw [hx1, one_mul]; exact hb
    · simp only [Bool.not_eq_true] at ho1; rw [ho1]; dsimp [cond]
      by_cases ho2 : bIsOne b = true
      · rw [ho2]; dsimp [cond]
        simp only [bIsOne, Bool.and_eq_true, beq_iff_eq] at ho2
        have hy1 : y = 1 := by
          unfold B224.Mem at hb
          rw [ho2.1, ho2.2, U224_cast, div_self (ne_of_gt U224R_pos)] at hb
          simp [sub_eq_zero] at hb; exact hb
        rw [hy1, mul_one]; exact ha
      · simp only [Bool.not_eq_true] at ho2; rw [ho2]; dsimp [cond]
        unfold B224.Mem at ha hb ⊢
        set u := U224R
        have hu : 0 < u := U224R_pos
        have hU_pos : (0 : Int) < U224 := by unfold U224; positivity
        set dx := x - (a.c : ℝ) / u
        set dy := y - (b.c : ℝ) / u
        have hx_eq : x = (a.c : ℝ) / u + dx := by ring
        have hy_eq : y = (b.c : ℝ) / u + dy := by ring
        set prod := a.c * b.c
        set m := prod / U224
        set e0 := prod % U224
        have hdiv_eq : (prod : Int) = U224 * m + e0 := (Int.mul_ediv_add_emod prod U224).symm
        have he0_nonneg : (0 : Int) ≤ e0 := Int.emod_nonneg prod (ne_of_gt hU_pos)
        have hprod_cast : ((a.c : ℝ) * (b.c : ℝ)) / (u * u) - (m : ℝ) / u =
            (e0 : ℝ) / (u * u) := by
          have hcast : (a.c : ℝ) * (b.c : ℝ) = u * (m : ℝ) + (e0 : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) hdiv_eq
            push_cast [prod] at this
            rw [U224_cast] at this
            exact this
          have hne : u ≠ 0 := ne_of_gt hu
          field_simp [hne]
          linarith
        have hdiff : x * y - (m : ℝ) / u =
            (e0 : ℝ) / (u * u) + ((a.c : ℝ) / u) * dy + ((b.c : ℝ) / u) * dx + dx * dy := by
          rw [hx_eq, hy_eq]
          calc ((a.c : ℝ) / u + dx) * ((b.c : ℝ) / u + dy) - (m : ℝ) / u
              = (((a.c : ℝ) * (b.c : ℝ)) / (u * u) - (m : ℝ) / u) +
                  ((a.c : ℝ) / u) * dy + ((b.c : ℝ) / u) * dx + dx * dy := by ring
            _ = _ := by rw [hprod_cast]
        rw [hdiff]
        set e : Int := e0 + (a.c.natAbs : Int) * b.r + (b.c.natAbs : Int) * a.r + a.r * b.r
        have htri :
            |(e0 : ℝ) / (u * u) + ((a.c : ℝ) / u) * dy + ((b.c : ℝ) / u) * dx + dx * dy| ≤
            |(e0 : ℝ) / (u * u)| + |((a.c : ℝ) / u) * dy| + |((b.c : ℝ) / u) * dx| + |dx * dy| := by
          have h1 := abs_add_le ((e0 : ℝ) / (u * u) + ((a.c : ℝ) / u) * dy + ((b.c : ℝ) / u) * dx) (dx * dy)
          have h2 := abs_add_le ((e0 : ℝ) / (u * u) + ((a.c : ℝ) / u) * dy) (((b.c : ℝ) / u) * dx)
          have h3 := abs_add_le ((e0 : ℝ) / (u * u)) (((a.c : ℝ) / u) * dy)
          linarith
        have ht1 : |(e0 : ℝ) / (u * u)| = (e0 : ℝ) / (u * u) := by
          rw [abs_of_nonneg (div_nonneg (by exact_mod_cast he0_nonneg) (by positivity))]
        have ht2 : |((a.c : ℝ) / u) * dy| ≤ (|(a.c : ℝ)| * (b.r : ℝ)) / (u * u) := by
          rw [abs_mul, abs_div, abs_of_pos hu]
          have := mul_le_mul_of_nonneg_left hb (div_nonneg (abs_nonneg (a.c : ℝ)) hu.le)
          simpa [div_mul_div_comm] using this
        have ht3 : |((b.c : ℝ) / u) * dx| ≤ (|(b.c : ℝ)| * (a.r : ℝ)) / (u * u) := by
          rw [abs_mul, abs_div, abs_of_pos hu]
          have := mul_le_mul_of_nonneg_left ha (div_nonneg (abs_nonneg (b.c : ℝ)) hu.le)
          simpa [div_mul_div_comm] using this
        have ht4 : |dx * dy| ≤ ((a.r : ℝ) * (b.r : ℝ)) / (u * u) := by
          rw [abs_mul]
          have := mul_le_mul ha hb (abs_nonneg _) (div_nonneg (B224.mem_nonneg_r ha) hu.le)
          simpa [div_mul_div_comm] using this
        have he_cast : (e : ℝ) = (e0 : ℝ) + |(a.c : ℝ)| * (b.r : ℝ) + |(b.c : ℝ)| * (a.r : ℝ) + (a.r : ℝ) * (b.r : ℝ) := by
          dsimp [e]; push_cast; rfl
        have hceil : (e : Int) ≤ U224 * ((e + U224 - 1) / U224) := by
          have hrem := Int.emod_lt_of_pos (e + U224 - 1) hU_pos
          have hdiv := Int.mul_ediv_add_emod (e + U224 - 1) U224
          omega
        have hceilR : (e : ℝ) / (u * u) ≤ (((e + U224 - 1) / U224 : Int) : ℝ) / u := by
          have hcR : (e : ℝ) ≤ u * (((e + U224 - 1) / U224 : Int) : ℝ) := by
            have := Int.cast_le (R := ℝ).mpr hceil
            push_cast at this
            rw [U224_cast] at this
            exact this
          have hne : u ≠ 0 := ne_of_gt hu
          rw [div_le_div_iff₀ (by positivity) hu]
          nlinarith
        have hsum_le : |(e0 : ℝ) / (u * u)| + |((a.c : ℝ) / u) * dy| + |((b.c : ℝ) / u) * dx| + |dx * dy| ≤ (e : ℝ) / (u * u) := by
          rw [he_cast, add_div, add_div, add_div]; linarith
        exact (htri.trans hsum_le).trans hceilR

/-- Soundness of exact `U224^2` integer-by-ball dot product. -/
lemma dotIntB224_sound :
    ∀ (as : List Int) (bs : List B224) (xs : List ℝ) (c0 r0 : Int) (acc : ℝ),
      as.length = bs.length → xs.length = bs.length →
      |acc - (c0 : ℝ) / (U224R * U224R)| ≤ (r0 : ℝ) / (U224R * U224R) →
      (∀ i (hi : i < bs.length) (hxi : i < xs.length), (bs[i]).Mem (xs[i])) →
      let res := dotIntB224 as bs (c0, r0)
      |(acc + (List.zipWith (fun (a : Int) (x : ℝ) => ((a : ℝ) / U224R) * x) as xs).sum) -
          (res.1 : ℝ) / (U224R * U224R)| ≤ (res.2 : ℝ) / (U224R * U224R)
  | [], [], [], c0, r0, acc, _, _, hacc, _ => by simpa [dotIntB224] using hacc
  | a :: as, b :: bs, x :: xs, c0, r0, acc, hlen1, hlen2, hacc, hmem => by
    simp only [List.length_cons] at hlen1 hlen2
    have hbx : b.Mem x := hmem 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have htail : ∀ i (hi : i < bs.length) (hxi : i < xs.length), (bs[i]).Mem (xs[i]) := by
      intro i hi hxi; exact hmem (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hxi)
    have hstep : |(acc + ((a : ℝ) / U224R) * x) - ((c0 + a * b.c : Int) : ℝ) / (U224R * U224R)| ≤
        ((r0 + (a.natAbs : Int) * b.r : Int) : ℝ) / (U224R * U224R) := by
      push_cast
      have h1 : acc + (a : ℝ) / U224R * x - ((c0 : ℝ) + (a : ℝ) * (b.c : ℝ)) / (U224R * U224R) =
          (acc - (c0 : ℝ) / (U224R * U224R)) + ((a : ℝ) / U224R) * (x - (b.c : ℝ) / U224R) := by ring
      rw [h1]
      have h2 : |((a : ℝ) / U224R) * (x - (b.c : ℝ) / U224R)| ≤
          (|(a : ℝ)| * (b.r : ℝ)) / (U224R * U224R) := by
        rw [abs_mul, abs_div, abs_of_pos U224R_pos]
        have := mul_le_mul_of_nonneg_left hbx (div_nonneg (abs_nonneg (a : ℝ)) U224R_pos.le)
        simpa [div_mul_div_comm] using this
      rw [add_div]
      exact (abs_add_le _ _).trans (add_le_add hacc h2)
    have ih := dotIntB224_sound as bs xs (c0 + a * b.c) (r0 + (a.natAbs : Int) * b.r)
      (acc + ((a : ℝ) / U224R) * x) (by omega) (by omega) hstep htail
    simpa [dotIntB224, List.zipWith_cons_cons, List.sum_cons, add_assoc] using ih
  | _ :: _, [], _, _, _, _, hlen1, _, _, _ => by simp at hlen1
  | [], _ :: _, _, _, _, _, hlen1, _, _, _ => by simp at hlen1
  | _ :: _, _ :: _, [], _, _, _, _, hlen2, _, _ => by simp at hlen2

end Ch6Upper.Dyadic224
