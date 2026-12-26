module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Vector.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section
set_option autoImplicit false

/-! TR-19 statement: computational definitions copied verbatim from the exact public
source pin 5a64c8609e4ea1d3e6c877152539b670daa7e941, with an independent matching statement namespace.
No formalization-specific library imports. The five endpoint placeholders belong only
to this trusted statement environment. -/
namespace Palomar.TR19

section
noncomputable section
variable {d : ℕ} (n : Fin d → ℕ)
abbrev Index := ∀ i, Fin (n i)

/-- A real tensor of shape `n`. -/
abbrev Tensor := Index n → ℝ

/-- A family of real vectors, one for each mode. -/
abbrev Inputs := ∀ i, Fin (n i) → ℝ

/-- Squared Frobenius norm. -/
def frobSq (T : Tensor n) : ℝ := ∑ a, (T a) ^ 2

/-- Each input has Euclidean norm one. -/
def unitInputs (x : Inputs n) : Prop := ∀ i, ∑ j, (x i j) ^ 2 = 1

/-- Evaluation of the associated multilinear form. -/
def contract (T : Tensor n) (x : Inputs n) : ℝ := ∑ a, T a * ∏ i, x i (a i)

/-- The spectral norm, using the absolute value of the real contraction. -/
def spectral (T : Tensor n) : ℝ :=
  sSup ((fun x => |contract n T x|) '' {x : Inputs n | unitInputs n x})

/-- Best rank-one approximation ratio on nonzero tensors. -/
def tau : ℝ :=
  sInf ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
end
end

def hrDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 4
  | 4 => 8
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | s + 8 => 16 * hrDim s
namespace Small
noncomputable section
open scoped Classical
def score (a b c : ℕ) : ℕ :=
  ∑ i : Fin a, ∑ j : Fin b, if (i.val ^^^ j.val) < c then 1 else 0
end
def count8 (a b c : ℕ) : ℕ :=
  a * (b / 8 * 8) + score a (b % 8) (min 8 (b % 8 + (c - b)))
def applies (a b c : ℕ) : Prop :=
  let j := c - b + 1
  a ≤ 4 ∨ c ≤ 8 ∨ a*b ≤ count8 a b c ∨
    (j < a ∧ (c % 8).choose j % 2 = 1 ∧ a*b ≤ count8 a b c + (a-j)) ∨
    (5 ≤ a ∧ b % 4 = 2 ∧ b = c)

instance (a b c : ℕ) : Decidable (applies a b c) := by
  unfold applies
  infer_instance
def regular (a r t : ℕ) : Prop :=
  a ≤ 4 ∨ r ≤ 1 ∨ 6 ≤ r ∨ 7 ≤ t ∨ (r = 2 ∧ t = 2) ∨
    (a ≤ 6 ∧ ((r = 2 ∧ 5 ≤ t) ∨ (r = 3 ∧ t = 6)))
end Small

namespace Xor
def source (j : Fin 8) (i : ℕ) : Fin 8 :=
  ⟨(j.val ^^^ i) % 8, Nat.mod_lt _ (by decide)⟩

/-- One vector per suffix. No list of tensor indices is materialized. -/
def histogram : (d : ℕ) → (Fin d → ℕ) → List.Vector ℕ 8
  | 0, _ => List.Vector.ofFn fun j => if j = 0 then 1 else 0
  | d + 1, n =>
    let prev := histogram d (fun k => n k.succ)
    List.Vector.ofFn fun j => ∑ i : Fin (n 0), prev.get (source j i.val)

/-- Number of input tuples with prescribed XOR in the low three bits. -/
def counts (d : ℕ) (n : Fin d → ℕ) (j : Fin 8) : ℕ := (histogram d n).get j
def omitted : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5,5,5,5), (5,5,5,6), (5,5,5,7), (5,5,6,6)]
end Xor

section
variable {d : ℕ} (n : Fin d → ℕ)
namespace Grid
abbrev IntTensor := Index n → ℤ

abbrev IntInputs := ∀ i, Fin (n i) → ℤ

/-- Integer tensors with coordinates in `[-K,K]`, excluding zero. -/
def tensors (K : ℕ) : Finset (IntTensor n) :=
  (Finset.Icc (fun _ : Index n => -(K : ℤ)) (fun _ => (K : ℤ))).erase 0

/-- Every integer input vector has coordinates in `[-K,K]` and is nonzero. -/
def inputs (K : ℕ) : Finset (IntInputs n) :=
  (Finset.Icc (fun (i : Fin d) (_ : Fin (n i)) => -(K : ℤ)) (fun _ _ => (K : ℤ))).filter
    fun x => ∀ i, x i ≠ 0
def score (A : IntTensor n) (y : IntInputs n) : ℚ :=
  (∑ a, (A a : ℚ) * ∏ i, (y i (a i) : ℚ)) ^ 2 /
    ((∑ a, (A a : ℚ) ^ 2) * ∏ i, ∑ j, (y i j : ℚ) ^ 2)

/-- Maximum for a fixed tensor in the finite problem. -/
def inputMax (K : ℕ) (A : IntTensor n) : ℚ :=
  if h : (inputs n K).Nonempty then (inputs n K).sup' h (score n A) else 0

end Grid

/-- Finite minimum of rational maxima at resolution `K`. -/
def gK (K : ℕ) : ℚ :=
  if h : (Grid.tensors n K).Nonempty then
    (Grid.tensors n K).inf' h (Grid.inputMax n K)
  else 0
def gridConstant : ℕ := 2 * (∏ i, n i) * ((∏ i, n i) + 1 + ∑ i, (n i + 1))
namespace Grid
def resolution (δ : ℚ) : ℕ := ⌊2 * (gridConstant n : ℚ) / δ⌋₊ + 1
end Grid
end

namespace Effective
open Polynomial
open scoped Polynomial
open Grid
def productBound (k : ℕ) : ℕ := max (3 * k + 2) ((2 * k + 1) * (k * k))

/-- Size bound for a polynomial of expression cost n after the split. -/
def splitBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => productBound (splitBound n)
namespace Projection
def headsBound (b : ℕ) : ℕ := b * (b + 1)

def padBound (b : ℕ) : ℕ := max (headsBound b + 1) (b + b)

def reducedBound (b : ℕ) : ℕ := max (b + headsBound b + 1) (b + 2 * b)

def nextBound (b : ℕ) : ℕ := padBound (reducedBound b)
def sweepBound (lower : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => lower b
  | k + 1, b => max (lower b) (headsBound b + b * sweepBound lower k (nextBound b))
def layersBound : ℕ → ℕ → ℕ
  | 0 => fun b => b
  | d + 1 => fun b => max b (sweepBound (layersBound d) b b)
end Projection
def projectBound (b : ℕ) : ℕ :=
  Projection.layersBound b (Projection.padBound b)
section
variable {d : ℕ} (n : Fin d → ℕ)
def startSize : ℕ := (∏ i, n i) + (∑ i, n i) + d + 6
end
section
variable (f : ℕ → ℕ)
def after : ℕ → ℕ → ℕ
  | 0, b => b
  | r+1, b => f (splitBound (after r b))
def gapSize (b : ℕ) : ℕ := splitBound (after f 2 (4*b+11)) + 1

def gapStep (b : ℕ) : ℚ := 1 / (gapSize f b : ℚ)
variable {d : ℕ} (n : Fin d → ℕ)
def rootSize : ℕ :=
  splitBound (after f (∏ i, n i)
    (startSize n + after f (∑ i, n i) (startSize n + startSize n))) + 1
end
noncomputable def decode : List ℤ → ℤ[X]
  | [] => 0
  | z :: xs => X * decode xs + C z
namespace Codes
def add (xs ys : List ℤ) : List ℤ :=
  xs.zipWith (· + ·) ys ++ xs.drop ys.length ++ ys.drop xs.length

def convolve : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | z :: xs, ys => add (0 :: convolve xs ys) (ys.map (z * ·))

def digits (b : ℕ) : List ℤ :=
  (List.range (2 * b + 1)).map (fun i : ℕ => (i : ℤ) - b)

def words (b : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 =>
    let tails := words b n
    (digits b).flatMap (fun z => tails.map (z :: ·))

def factors (b : ℕ) : List (List ℤ) :=
  (words b (b + 1)).filter (fun xs => decide (xs.all (· == 0) ≠ true))
end Codes
def universal (b : ℕ) : List ℤ :=
  (Codes.factors b).foldl (fun a xs => Codes.convolve xs a) [1]
structure Output where
  coefficients : List ℤ
  lower : ℚ
  upper : ℚ
  deriving Repr

/-- The integers encode a polynomial in increasing powers. -/
def Output.Contains (o : Output) (s : ℝ) : Prop :=
  s ∈ Set.Icc (o.lower : ℝ) (o.upper : ℝ) ∧
  (decode o.coefficients).eval₂ (Int.castRingHom ℝ) s = 0

/-- The interval is positive, both endpoints are strict and the
represented real number is the unique real root in the closed interval. -/
def Output.Identifies (o : Output) (r : ℝ) : Prop :=
  decode o.coefficients ≠ 0 ∧ 0 < o.lower ∧
  (o.lower : ℝ) < r ∧ r < (o.upper : ℝ) ∧
  ∀ s : ℝ, o.Contains s ↔ s = r
section
variable {d : ℕ} (f : ℕ → ℕ) (n : Fin d → ℕ)
def enumerate : Output :=
  let size := rootSize f n
  let gap := gapStep f size
  let mid := gK n (resolution n gap)
  ⟨universal size, mid - gap/2, mid + gap/2⟩
end
def arithmetic {d : ℕ} (n : Fin d → ℕ) : Output := enumerate projectBound n
def linear (m : ℕ) : Output :=
  ⟨[-1,m], 1 / (2*m : ℚ), 2 / (m : ℚ)⟩
open _root_.Palomar.TR19.Small
section
variable {d : ℕ}
def triple (a b c : ℕ) : Option ℕ :=
  if a ≤ 8 ∧ applies a b c then
    some (count8 a b c)
  else if b = c ∧ b % 2 = 1 ∧ (hrDim (a-1) ∣ b-1 ∨ hrDim (a-1) ∣ b+1) then
    some (a*(b-1)+1)
  else none

def fourth (a k b c : ℕ) : Option ℕ :=
  if b = c ∧ b % 2 = 1 ∧ (hrDim (k-1) ∣ b-1 ∨ hrDim (k-1) ∣ b+1) then
    some (a*(k*(b-1)+1))
  else none
def shortcut (n : Fin d → ℕ) : Option ℕ :=
  if h : d = 3 then
    let v : Fin 3 → ℕ := h ▸ n
    triple (v 0) (v 1) (v 2)
  else if h : d = 4 then
    let v : Fin 4 → ℕ := h ▸ n
    fourth (v 0) (v 1) (v 2) (v 3)
  else none
end
def quick : (d : ℕ) → (Fin d → ℕ) → Option ℕ
  | 0, _ => none
  | d+1, n =>
    let size := ∏ i : Fin d, n i.castSucc
    if size ≤ n (Fin.last d) then some size
    else
      match shortcut n with
      | some r => some r
      | none =>
        if ∃ i : Fin d, hrDim (n 0 - 1) ∣ n i.succ then
          (quick d (fun i => n i.succ)).map (fun x => n 0 * x)
        else none
def oddPrefix : {d : ℕ} → (Fin d → ℕ) → Option ℕ
  | 0, _ => none
  | 1, _ => none
  | 2, _ => none
  | d + 3, n =>
    let t := fun i : Fin 3 => n (Fin.natAdd d i)
    let L := List.ofFn fun i : Fin d => n (Fin.castAdd 3 i)
    let v := fun i : Fin (d + 1) => n (Fin.castAdd 2 i)
    if t 2 = t 1 ∧ t 1 % 2 = 1 ∧
       (hrDim (t 0 - 1) ∣ t 1 - 1 ∨ hrDim (t 0 - 1) ∣ t 1 + 1) ∧
       quick (d + 1) v = some L.prod then
      some (L.prod * (t 0 * (t 1 - 1) + 1))
    else none
def fourSpecial (n : Fin 4 → ℕ) : Option ℕ :=
  if n = ![2,3,5,7] then some 29 else
  if n = ![3,3,5,6] then some 41 else
  if n = ![3,3,5,7] then some 43 else
  if n = ![3,3,6,6] then some 46 else
  if n = ![3,3,6,7] then some 50 else
  if n = ![5,5,6,7] then some 134 else
  none
def extra {d : ℕ} (n : Fin d → ℕ) : Option ℕ :=
  if h : d = 4 then fourSpecial (h ▸ n) else none
def dispatch : (d : ℕ) → (Fin d → ℕ) → Option ℕ
  | 0, _ => none
  | d+1, n =>
    match quick (d+1) n with
    | some k => some k
    | none =>
      match oddPrefix n with
      | some k => some k
      | none =>
        match extra n with
        | some k => some k
        | none =>
          match dispatch d (fun i => n i.succ) with
          | none => none
          | some k =>
            if (∃ i : Fin d, hrDim (n 0 - 1) ∣ n i.succ) ∨
                ((∀ i, n i ≤ 8) ∧ Xor.counts (d+1) n 0 = n 0 * k) then
              some (n 0 * k)
            else none
end Effective

open Effective
section
variable {d : ℕ} (n : Fin d → ℕ)
def solve : Output :=
  match dispatch d n with
  | some m => linear m
  | none => arithmetic n

theorem palomar_answer (_hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) :
    (solve n).Identifies (tau n ^ 2) ∧ (∃! s : ℝ, (solve n).Contains s) ∧
    ∀ s : ℝ, (solve n).Contains s →
      IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
        (Real.sqrt s) ∧
      IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
        (Real.sqrt s) ∧
      ∃ T : Tensor n, frobSq n T = 1 ∧ spectral n T = Real.sqrt s := by sorry

theorem palomar_entrywise (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) :
    let out := solve n
    let root := fun s : ℝ =>
      (out.lower : ℝ) ≤ s ∧ s ≤ (out.upper : ℝ) ∧
      out.coefficients.foldr (fun (z : ℤ) (acc : ℝ) => (z : ℝ) + s * acc) (0 : ℝ) = 0
    0 < out.lower ∧ (∃! s, root s) ∧
    ∀ s, root s →
      (∀ T : (∀ i, Fin (n i)) → ℝ, ∃ x : ∀ i, Fin (n i) → ℝ,
        (∀ i, ∑ j, x i j ^ 2 = 1) ∧
        Real.sqrt s * Real.sqrt (∑ a, T a ^ 2) ≤ |∑ a, T a * ∏ i, x i (a i)|) ∧
      ∃ U : (∀ i, Fin (n i)) → ℝ, (∑ a, U a ^ 2) = 1 ∧
        (∀ x : ∀ i, Fin (n i) → ℝ, (∀ i, ∑ j, x i j ^ 2 = 1) →
          |∑ a, U a * ∏ i, x i (a i)| ≤ Real.sqrt s) ∧
        ∃ y : ∀ i, Fin (n i) → ℝ, (∀ i, ∑ j, y i j ^ 2 = 1) ∧
          |∑ a, U a * ∏ i, y i (a i)| = Real.sqrt s := by sorry
end
namespace Small
variable {a b c : ℕ}
theorem palomar_exact_three (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 8) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by sorry

theorem palomar_periodic (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h8 : a ≤ 8)
    (h : regular a (b % 8) (min 8 (b % 8 + (c-b)))) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by sorry
end Small
namespace Xor
theorem palomar_table {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 8) (h : (a,b,c,d) ∉ omitted) :
    tau ![a,b,c,d] = 1 / Real.sqrt (counts 4 ![a,b,c,d] 0 : ℝ) := by sorry
end Xor
end Palomar.TR19
