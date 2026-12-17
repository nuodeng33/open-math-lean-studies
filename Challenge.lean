module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Order.Monotone
@[expose] public section
set_option maxHeartbeats 4000000

section
open MeasureTheory Set
open scoped Interval namespace MAIS noncomputable section
def relu (x : ℝ) : ℝ := max 0 x
def variance (s : ℝ) : ℝ := (1 - s) * (1 + 3 * s) / 12
def pairExpectation (s : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  s ^ 2 * f 0 0 +
    s * (1 - s) * ((∫ x in 0..1, f x 0) + ∫ y in 0..1, f 0 y) +
    (1 - s) ^ 2 * (∫ x in 0..1, ∫ y in 0..1, f x y)
/-- Loss of a tied single-axis encoder and ReLU decoder on two features. -/
def tiedLoss (w₁ w₂ b₁ b₂ x y : ℝ) : ℝ :=
  let h := w₁ * x + w₂ * y
  (x - relu (w₁ * h + b₁)) ^ 2 + (y - relu (w₂ * h + b₂)) ^ 2
end end MAIS end section
open MeasureTheory Set
open scoped BigOperators Interval namespace MAIS.AlignmentFrontier noncomputable section
/-- The sparse-uniform law, with Lebesgue mass one on the closed unit interval. -/
def coordinateLaw (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal s • Measure.dirac 0 +
    ENNReal.ofReal (1 - s) • (volume.restrict (Icc 0 1))
/-- The product law of the input coordinates. -/
def inputLaw (m : ℕ) (s : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => coordinateLaw s
/-- A two-layer ReLU autoencoder with arbitrary encoder and decoder biases. -/
structure Parameters (m k : ℕ) where
  encoder : Fin k → Fin m → ℝ
  hiddenBias : Fin k → ℝ
  decoder : Fin m → Fin k → ℝ
  outputBias : Fin m → ℝ
def hidden {m k : ℕ} (p : Parameters m k) (x : Fin m → ℝ) (j : Fin k) : ℝ :=
  relu ((∑ i, p.encoder j i * x i) + p.hiddenBias j)
def reconstruct {m k : ℕ} (p : Parameters m k) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  relu ((∑ j, p.decoder i j * hidden p x j) + p.outputBias i)
def squaredError {m k : ℕ} (p : Parameters m k) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (x i - reconstruct p x i)^2
def populationLoss {m k : ℕ} (s : ℝ) (p : Parameters m k) : ℝ :=
  ∫ x, ∑ i, squaredError p x i ∂inputLaw m s
/-- For a nonzero row, an alignment of at least 1 - δ means that a favorite
coordinate accounts for at least that fraction of its squared norm.
Zero rows are allowed, including when the entire encoder vanishes. -/
def Admissible {m k : ℕ} (δ : ℝ) (p : Parameters m k) : Prop :=
  ∀ j, p.encoder j = 0 ∨ ∃ i, (1 - δ) * (∑ l, p.encoder j l ^ 2) ≤ p.encoder j i ^ 2
/-- The alignment of one encoder row, extended by one at a zero row. -/
def rowAlignment {m : ℕ} [NeZero m] (w : Fin m → ℝ) : ℝ := by
  classical
  exact if w = 0 then 1
    else ((Finset.univ.image (fun i => w i ^ 2)).max'
      (Finset.univ_nonempty.image _)) / (∑ i, w i ^ 2)
/-- The weakest nonzero-row alignment, with value one if all rows are zero. -/
def monosemanticity {m k : ℕ} [NeZero m] (p : Parameters m k) : ℝ := by
  classical
  exact (insert 1 (Finset.univ.image (fun j => rowAlignment (p.encoder j)))).min' (by simp)
/-- The loss infimum over all parameter vectors satisfying the alignment budget. -/
def frontier (m k : ℕ) (s δ : ℝ) : ℝ :=
  sInf {a | ∃ p : Parameters m k, Admissible δ p ∧ populationLoss s p = a}
/-- The impurity threshold, with value one if the improvement set is empty. -/
def impurityThreshold (m k : ℕ) (s : ℝ) : ℝ := by
  classical
  let improves := {δ : ℝ | δ ∈ Icc 0 1 ∧ frontier m k s δ < frontier m k s 0}
  exact if improves.Nonempty then sInf improves else 1
end end MAIS.AlignmentFrontier end section
open MeasureTheory Set Filter
open scoped Topology BigOperators namespace MAIS.AlignmentFrontier.FullRank noncomputable section
abbrev X := Fin 3 → ℝ
abbrev Y := Fin 2 → ℝ
abbrev Weights := (Fin 2 → X) × Y × (Fin 3 → Y) × X
def params (p : Weights) : Parameters 3 2 := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
def loss (s : ℝ) (p : Weights) : ℝ := populationLoss s (params p)
def W (p : Weights) : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of p.1
def V (p : Weights) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of p.2.2.1
def full (p : Weights) := (W p).rank = 2 ∧ (V p).rank = 2
section Law
variable {s : ℝ} (hs : 0 < s) (hs' : s < 1)
def separation (s : ℝ) (p q : Weights) : ℝ :=
  ∫ x, ∑ i, (reconstruct (params p) x i - reconstruct (params q) x i)^2 ∂ inputLaw 3 s
/-- Every neighborhood contains a different weight vector with the same population loss. -/
def Flat (s : ℝ) (p : Weights) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ q ∈ U, q ≠ p ∧ loss s q = loss s p
include hs hs' in
theorem proposition4 :
    ∃ p q : Weights, IsLocalMin (loss s) p ∧ IsLocalMin (loss s) q ∧
      Flat s p ∧ Flat s q ∧ full p ∧ full q ∧
      monosemanticity (params p) = 1 ∧ monosemanticity (params q) = 1/2 ∧
      loss s p = (1-s)/3 ∧ loss s q = (1-s)/3 ∧
      reconstruct (params p) ≠ reconstruct (params q) ∧
      separation s p q = 2*(1-s)/3 := by sorry
end Law end end MAIS.AlignmentFrontier.FullRank end section
open MeasureTheory Set Filter
open scoped Topology BigOperators Interval namespace MAIS.AlignmentFrontier.Jump noncomputable section
def rightLoss (m k : ℕ) (s : ℝ) : ℝ := sSup (frontier m k s '' Ioi 0)
/-- Theorem 3, k = 1: the actual right limit, sharp comparison and strict-jump regime. -/
theorem theorem3_one {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : 0 < s) (hs' : s < 1) :
    Tendsto (frontier m 1 s) (𝓝[>] 0) (𝓝 (rightLoss m 1 s)) ∧
    rightLoss m 1 s ≤ ((m-2 : ℕ) : ℝ) * variance s + min (variance s) ((1-s)^2/3) ∧
    (3/7 < s → rightLoss m 1 s < frontier m 1 s 0) := by sorry
end end MAIS.AlignmentFrontier.Jump end section
open MeasureTheory Set Filter
open scoped Topology BigOperators namespace MAIS.AlignmentFrontier.Jump noncomputable section
variable {m k n r t : ℕ}
variable {s e δ : ℝ}
theorem theorem3_many {m k : ℕ} {s : ℝ} (hk : 2 ≤ k) (hm : k < m)
    (hs : 0 < s) (hs' : s < 1) :
    Tendsto (frontier m k s) (𝓝[>] 0) (𝓝 (rightLoss m k s)) ∧
    rightLoss m k s ≤ ((m-k : ℕ):ℝ) * variance s -
      ((min (k-1) (m-k):ℕ):ℝ) * (1-s) * s^4 / 6 ∧
    ((m-k : ℕ):ℝ) * variance s - ((min (k-1) (m-k):ℕ):ℝ) * (1-s) * s^4 / 6 <
      frontier m k s 0 := by sorry
end end MAIS.AlignmentFrontier.Jump end section
open MeasureTheory Set
open scoped BigOperators namespace MAIS.AlignmentFrontier.Tied noncomputable section
variable {m n t : ℕ}
abbrev Mat (m n : ℕ) := Fin n → Fin m → ℝ
def Sparse (W : Mat m n) : Prop :=
  ∀ i j k, W j i ≠ 0 → W k i ≠ 0 → j = k
def mid (W : Mat m n) (x : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, W j i * x i
def output (W : Mat m n) (b x : Fin m → ℝ) (i : Fin m) : ℝ :=
  relu ((∑ j, W j i * mid W x j) + b i)
def err (W : Mat m n) (b x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (x i - output W b x i)^2
def loss (s : ℝ) (W : Mat m n) (b : Fin m → ℝ) : ℝ :=
  ∫ x, ∑ i, err W b x i ∂inputLaw m s
def Q (m n : ℕ) (s : ℝ) : ℝ :=
  sInf {a | ∃ (W : Mat m n) (b : Fin m → ℝ), Sparse W ∧ loss s W b = a}
/-- Theorem 5: global tied-network upper bound and both strict calibration gaps. -/
theorem theorem5 {s : ℝ} (hn : 1 ≤ n) (hm : 2*n ≤ m) (hs : 0 < s) (hs' : s < 1) :
    let bound := ((m-2*n : ℕ):ℝ) * variance s + (n:ℝ) * min
      (variance s - (1-s)*s^4/6) ((1-s)^2/3 - (1-s)^3/(24*(1+3*s)))
    Q m n s ≤ bound ∧ bound <
      min (((m-n : ℕ):ℝ) * variance s)
        ((n:ℝ)*(1-s)^2/3 + ((m-2*n : ℕ):ℝ)*variance s) := by sorry
end end MAIS.AlignmentFrontier.Tied end section
open MeasureTheory Set
open scoped BigOperators namespace MAIS.AlignmentFrontier.Tied noncomputable section
variable {m n : ℕ} {s : ℝ}
/-- The one-axis optimum, including the empty problem. -/
def F (d : ℕ) (s : ℝ) : ℝ := Q d 1 s
abbrev Sizes (n : ℕ) := Fin n → ℕ
/-- Exact decomposition, for positive width and all input sizes; empty blocks allowed. -/
theorem proposition6 (m : ℕ) (hn : 0 < n) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsLeast {a | ∃ d : Sizes n, (∑ j, d j) = m ∧ (∑ j, F (d j) s) = a} (Q m n s) := by sorry
end end MAIS.AlignmentFrontier.Tied end section
open Set namespace MAIS.AlignmentFrontier.Tied.Pair noncomputable section
variable {s a b : ℝ}
def C (s a : ℝ) : ℝ := s*(1-s)/((3 : ℕ) : ℝ) + (1-s)^2/((8 : ℕ) : ℝ) +
    (s*(1-s)/((2 : ℕ) : ℝ) + (1-s)^2/((3 : ℕ) : ℝ))*a + (1-s)^2*(a^2/((4 : ℕ) : ℝ)-a^3/((6 : ℕ) : ℝ)+a^4/((24 : ℕ) : ℝ))
def H (s a : ℝ) : ℝ := variance s + ((2 : ℕ) : ℝ) *(s*(1-s)/((2 : ℕ) : ℝ)+(1-s)^2/((6 : ℕ) : ℝ))*a +
    (s^2+s*(1-s)+(1-s)^2/((2 : ℕ) : ℝ))*a^2+(1-s)*a^3/((3 : ℕ) : ℝ)-(1-s)^2*a^4/((12 : ℕ) : ℝ)
def C' (s a : ℝ) : ℝ := (s*(1-s)/((2 : ℕ) : ℝ) + (1-s)^2/((3 : ℕ) : ℝ)) + (1-s)^2*(a/((2 : ℕ) : ℝ)-a^2/((2 : ℕ) : ℝ)+a^3/((6 : ℕ) : ℝ))
def H' (s a : ℝ) : ℝ := ((2 : ℕ) : ℝ) *(s*(1-s)/((2 : ℕ) : ℝ)+(1-s)^2/((6 : ℕ) : ℝ)) +
    ((2 : ℕ) : ℝ) *(s^2+s*(1-s)+(1-s)^2/((2 : ℕ) : ℝ))*a+(1-s)*a^2-(1-s)^2*a^3/((3 : ℕ) : ℝ)
def K (s a : ℝ) : ℝ := ((2 : ℕ) : ℝ) *C' s a*H s a-C s a*H' s a
end end MAIS.AlignmentFrontier.Tied.Pair end section
open Set MeasureTheory namespace MAIS.AlignmentFrontier.Tied.Pair noncomputable section
variable {s a t : ℝ}
def balanced (s t b₁ b₂ : ℝ) : ℝ :=
  pairExpectation s (tiedLoss (Real.sqrt t) (-Real.sqrt t) b₁ b₂)
def scale (s a : ℝ) : ℝ := C s a / H s a
def B₂ (s a : ℝ) : ℝ := ((2 : ℕ) : ℝ) *(1-s)/((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * C s a ^ 2 / H s a
/-- Lemma 7. The root is unique on (0,1). At this root the exact value is attained,
and only the specified scale and pair of biases attain it. -/
theorem lemma7 (hs : 0 < s) (hs' : s < 1) :
    (∃! a, a ∈ Ioo (0:ℝ) 1 ∧ K s a = 0) ∧
    ∀ a ∈ Ioo (0:ℝ) 1, K s a = 0 →
      0 < scale s a ∧
      IsLeast {r | ∃ t b₁ b₂ : ℝ, 0 ≤ t ∧ balanced s t b₁ b₂ = r} (B₂ s a) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ b₁ b₂, balanced s t b₁ b₂ = B₂ s a ↔
        t = scale s a ∧ b₁ = t*a ∧ b₂ = t*a := by sorry
end end MAIS.AlignmentFrontier.Tied.Pair end section
open Set Filter
open scoped Topology namespace MAIS.AlignmentFrontier.Tied.Pair noncomputable section
variable {s a : ℝ}
def optRoot (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then sInf {a : ℝ | a ∈ Ioo (0:ℝ) 1 ∧ K s a = 0} else 0
end end MAIS.AlignmentFrontier.Tied.Pair end section
open Set MeasureTheory Filter
open scoped Interval Topology namespace MAIS.AlignmentFrontier.Tied.Pair noncomputable section
variable {s : ℝ} {m n : ℕ}
def Owns (W : Mat m n) (j : Fin n) (i : Fin m) : Prop :=
  ∀ k, k ≠ j → W k i = 0
variable {W : Mat m n} {b : Fin m → ℝ} {i j : Fin m} {l : Fin n}
end end MAIS.AlignmentFrontier.Tied.Pair end section
open Set MeasureTheory
open scoped BigOperators namespace MAIS.AlignmentFrontier.Tied.Pair noncomputable section
variable {s : ℝ} {m n : ℕ} {W : Mat m n} {b : Fin m → ℝ}
abbrev Layout (m n : ℕ) := (Fin n ⊕ Fin n) ≃ Fin m
structure Grouped (W : Mat m n) (c : Layout m n) : Prop where
  left : ∀ j, Owns W j (c (.inl j))
  right : ∀ j, Owns W j (c (.inr j))
variable {c : Layout m n}
end end MAIS.AlignmentFrontier.Tied.Pair end section
open Set Filter
open scoped BigOperators Topology namespace MAIS.AlignmentFrontier.Tied.Pair noncomputable section
variable {s : ℝ} {m n : ℕ}
def best (s : ℝ) := B₂ s (optRoot s)
def α (s : ℝ) := scale s (optRoot s)
def IsStack (s : ℝ) (W : Mat m n) (b : Fin m → ℝ) : Prop :=
  ∃ c : Layout m n, Grouped W c ∧ ∀ j,
    W j (c (.inl j)) = Real.sqrt (α s) ∧ W j (c (.inr j)) = -Real.sqrt (α s) ∧
    b (c (.inl j)) = α s * optRoot s ∧ b (c (.inr j)) = α s * optRoot s
/-- The entire high-sparsity statement, including existence and all minimizers. -/
theorem theorem8 (hn : 0 < n) :
    (∃ Sₙ : ℝ, Sₙ < 1 ∧ ∀ s ∈ Ioo Sₙ 1,
      Q (2*n) n s = n * F 2 s ∧ F 2 s = best s ∧ Q (2*n) n s = n * best s ∧
      (∃ (W : Mat (2*n) n) (b : Fin (2*n) → ℝ), Sparse W ∧ loss s W b = Q (2*n) n s) ∧
      ∀ (W : Mat (2*n) n) (b : Fin (2*n) → ℝ),
        Sparse W → loss s W b = Q (2*n) n s → IsStack s W b) ∧
    Tendsto (fun s => Q (2*n) n s/(1-s)^2) (𝓝[<] (1:ℝ)) (𝓝 ((n:ℝ)/3)) := by sorry
end end MAIS.AlignmentFrontier.Tied.Pair end section
open Set MeasureTheory
open scoped BigOperators Classical namespace MAIS.AlignmentFrontier.Tied.Recovery noncomputable section
variable {m d : ℕ} {D : Fin d → ℝ} {α h M : ℝ}
def sign (σ : Bool) : ℝ := if σ then 1 else -1
def legal (D : Fin d → ℝ) : Prop := ∀ i, |D i| ≤ 1
def signs (w : Fin m → ℝ) : Set Bool := {σ | ∃ i, 0 < sign σ * w i}
def coeff (D z : Fin d → ℝ) := ∑ i, D i * z i
def penalty (D : Fin d → ℝ) (α h : ℝ) (z : Fin d → ℝ) : ℝ :=
  (h - coeff D z)^2 + α * ∑ i, z i
def optimum (D : Fin d → ℝ) (α h : ℝ) : ℝ := sInf
  {c | ∃ z : Fin d → ℝ, (∀ i, 0 ≤ z i) ∧ penalty D α h z = c}
end end MAIS.AlignmentFrontier.Tied.Recovery end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.AlignmentFrontier.Tied.Recovery noncomputable section
variable {s α : ℝ} {m : ℕ} {σ : Bool} {w : Fin m → ℝ}
def hidden (w x : Fin m → ℝ) := ∑ i, w i*x i
def height (w : Fin m → ℝ) (σ : Bool) := ∑ i, relu (sign σ*w i)
end end MAIS.AlignmentFrontier.Tied.Recovery end section
open Set
open scoped BigOperators Classical namespace MAIS.AlignmentFrontier.Tied.Recovery noncomputable section
variable {m d : ℕ} {w : Fin m → ℝ} {D : Fin d → ℝ} {ε : ℝ}
def Thin (w : Fin m → ℝ) := ∀ σ i j, 0 < sign σ * w i → 0 < sign σ * w j → i = j
def Matched (w : Fin m → ℝ) (D : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∃ f : {i // w i ≠ 0} ↪ Fin d, ∀ i, D (f i) ≠ 0 ∧
    1-ε ≤ w i * D (f i) / (|w i| * |D (f i)|)
end end MAIS.AlignmentFrontier.Tied.Recovery end section
open Set MeasureTheory
open scoped BigOperators Classical namespace MAIS.AlignmentFrontier.Tied.Recovery noncomputable section
variable {m d : ℕ} {w : Fin m → ℝ} {D : Fin d → ℝ} {s α ε : ℝ} {p : Set Bool}
def objective (w : Fin m → ℝ) (D : Fin d → ℝ) (s α : ℝ) :=
  ∫ x, optimum D α (hidden w x) ∂inputLaw m s
def Optimal (w : Fin m → ℝ) (D : Fin d → ℝ) (s α : ℝ) :=
  legal D ∧ ∀ A : Fin d → ℝ, legal A → objective w D s α ≤ objective w A s α
def Recovers (w : Fin m → ℝ) (d : ℕ) (s α ε : ℝ) :=
  ∀ D : Fin d → ℝ, Optimal w D s α → Matched w D ε
end end MAIS.AlignmentFrontier.Tied.Recovery end section
open Set MeasureTheory namespace MAIS.AlignmentFrontier.Tied.Projection noncomputable section
abbrev Pt := Fin 2 → ℝ
abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ
def Z (s : ℝ) (P : Plane) (x : Pt) (i : Fin 2) : ℝ :=
  (1-s)/((2 : ℕ) : ℝ) + ∑ j, P i j * (x j - (1-s)/((2 : ℕ) : ℝ))
def error (s : ℝ) (P : Plane) (x : Pt) : ℝ := ∑ i, (x i - Z s P x i)^2
def clipped (s : ℝ) (P : Plane) (x : Pt) : ℝ := ∑ i, (x i - relu (Z s P x i))^2
def saved (s : ℝ) (P : Plane) (x : Pt) : ℝ :=
  ∑ i, if Z s P x i < 0 then Z s P x i ^ 2 - ((2 : ℕ) : ℝ) *x i*Z s P x i else 0
theorem lemma1 {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (P : Plane) (hsym : P.transpose = P) (hid : P * P = P) (hr : P.rank = 1) :
    (∫ x, error s P x ∂inputLaw 2 s) = variance s ∧
    (∫ x, error s P x ∂inputLaw 2 s) - (∫ x, clipped s P x ∂inputLaw 2 s) =
      (∫ x, saved s P x ∂inputLaw 2 s) ∧ 0 ≤ (∫ x, saved s P x ∂inputLaw 2 s) := by sorry
end end MAIS.AlignmentFrontier.Tied.Projection end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.AlignmentFrontier.Tied.Recovery noncomputable section
variable {m d : ℕ} {w : Fin m → ℝ} {s α ε c : ℝ}
def Coherent (w : Fin m → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ i j, i ≠ j → w i ≠ 0 → w j ≠ 0 → |w i*w j| / (|w i| * |w j|) ≤ c
def Qrec (m d : ℕ) (s α ε : ℝ) : ℝ :=
  sInf {a | ∃ (W : Mat m 1) (b : Fin m → ℝ),
    Sparse W ∧ Recovers (W 0) d s α ε ∧ loss s W b = a}
def Prec (m d : ℕ) (s α ε c : ℝ) : ℝ :=
  sInf {a | ∃ (W : Mat m 1) (b : Fin m → ℝ),
    Coherent (W 0) c ∧ Recovers (W 0) d s α ε ∧ loss s W b = a}
end end MAIS.AlignmentFrontier.Tied.Recovery end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.AlignmentFrontier.Tied.Recovery noncomputable section
variable {m t d : ℕ} {s α ε c : ℝ}
/-- Both clauses of Proposition 9 and the two agreement cases in its proof. -/
theorem proposition9 (m d : ℕ) (hs : 0 < s) (hs' : s < 1)
    (ha : 0 < α) (he : 0 ≤ ε) (he' : ε < 1) :
    (∀ w : Fin m → ℝ, Recovers w d s α ε ↔
      Thin w ∧ Fintype.card (signs w) ≤ d ∧ ∀ σ ∈ signs w, α/2 < height w σ) ∧
    (2 ≤ m → 2 ≤ d → α ≤ Real.sqrt 2 → ∀ c ∈ Ico (0:ℝ) 1,
      Qrec m d s α ε < Prec m d s α ε c ∧
      Prec m d s α ε c = ((m-1:ℕ):ℝ)*variance s) ∧
    Qrec m d s α ε = Prec m d s α ε 1 ∧
    (d = 1 → ∀ c ∈ Icc (0:ℝ) 1, Qrec m d s α ε = Prec m d s α ε c) := by sorry
end end MAIS.AlignmentFrontier.Tied.Recovery end section
open Set namespace MAIS.AlignmentFrontier.Tied.Paper noncomputable section
theorem theorem2 {m k : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : 0 < k) (hkm : k < m) :
    frontier m k s 0 = ((m - k : ℕ) : ℝ) * variance s ∧
    impurityThreshold m k s = 0 ∧
    (∀ δ : ℝ, 0 < δ → frontier m k s δ < frontier m k s 0) ∧
    ∀ e ∈ Ioo (0 : ℝ) 1, frontier m k s (e^2/(1+e^2)) ≤
      ((m-k:ℕ):ℝ)*variance s - s^2*((1-s)/2)^2*e^2*(1-e)^2/(1+e^2)^2 := by sorry
end end MAIS.AlignmentFrontier.Tied.Paper end
