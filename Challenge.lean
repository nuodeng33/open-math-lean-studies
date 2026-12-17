module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic
@[expose] public section
set_option maxHeartbeats 4000000
theorem o2RealTwoWitness : (1 + 1 : ℕ).AtLeastTwo := inferInstance
namespace MAIS.O2.Radius end MAIS.O2.Radius namespace MAIS.O2.Sparse end MAIS.O2.Sparse section
open Set
open scoped BigOperators Classical namespace MAIS.O2.Example noncomputable section
abbrev Query := {q : Fin 4 → ℚ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
abbrev Coin := ↥(Icc (0:ℝ) 1)
abbrev Policy := Query → Coin
def window := Icc (3/8:ℝ) (5/8)
def profile : Fin 4 → Bool → Bool := ![id,fun _ => false,fun _ => true,not]
def utility (a x : Bool) : ℝ := if a=x then 1 else 0
def payoff (θ : ℝ) (j : Fin 4) (a : Bool) :=
  (1-θ)*utility a (profile j false) + θ*utility a (profile j true)
def advantage (θ : ℝ) (j : Fin 4) := payoff θ j true - payoff θ j false
def mixed (θ : ℝ) (q : Query) (a : Bool) :=
  ∑ j, (q.val j:ℝ) * payoff θ j a
def regret (θ : ℝ) (q : Query) (p : ℝ) :=
  max (mixed θ q false) (mixed θ q true) -
    ((1-p)*mixed θ q false + p*mixed θ q true)
def Legal (θ δ : ℝ) (π : Policy) : Prop := ∀ q, regret θ q (π q) ≤ δ
def identified (δ : ℝ) (π : Policy) : Set ℝ := {θ | θ ∈ window ∧ Legal θ δ π}
def diamDistances (T : Set ℝ) : Set ℝ := {r | ∃ x ∈ T, ∃ y ∈ T, |y-x| = r}
end end MAIS.O2.Example end section
open Set MeasureTheory
open scoped BigOperators Classical namespace MAIS.O2.Example noncomputable section
abbrev Hist := List Bool
abbrev Script := (Hist → Query) × (Hist → Coin)
abbrev Strategy := {ν : Measure Script // IsProbabilityMeasure ν}
abbrev World (δ : ℝ) := {u : ℝ × Policy // u.1 ∈ window ∧ Legal u.1 δ u.2}
def channel (ζ : ℝ) (π : Policy) (q : Query) := ζ+(1-2*ζ)*(π q : ℝ)
/-- Integrate any test on the full private script and reversed response history.
The displayed two weights are the conditional Bernoulli probabilities at that node. -/
def play (ζ : ℝ) (π : Policy) (f : Hist → Script → ℝ) : ℕ → Hist → Script → ℝ
  | 0,h,a => f h a
  | n+1,h,a =>
    (1-channel ζ π (a.1 h))*play ζ π f n (false::h) a +
    channel ζ π (a.1 h)*play ζ π f n (true::h) a
def residual (θ : ℝ) (h : Hist) (a : Script) : ℝ := |(a.2 h:ℝ)-θ|
def expected (N : ℕ) (ζ : ℝ) (ν : Strategy) (π : Policy) (θ : ℝ) : ℝ :=
  ∫ a, play ζ π (residual θ) N [] a ∂ν.val
end end MAIS.O2.Example end section
open Set MeasureTheory
open scoped BigOperators Classical namespace MAIS.O2.Example noncomputable section
def risks (N : ℕ) (ζ δ : ℝ) (ν : Strategy) : Set ℝ :=
  Set.range fun u : World δ => expected N ζ ν u.val.2 u.val.1
def worst (N : ℕ) (ζ δ : ℝ) (ν : Strategy) := sSup (risks N ζ δ ν)
def minimax (N : ℕ) (ζ δ : ℝ) := sInf (Set.range (worst N ζ δ))
def direct : Query := ⟨![1,0,0,0],by
  constructor
  · intro j; fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_succ]⟩
theorem middleHalfMemPalomar : (1/((2 : ℕ) : ℝ)) ∈ Icc (0 : ℝ) 1 := by norm_num
def middle : Script := (fun _ => direct, fun _ => ⟨1/((2 : ℕ) : ℝ),middleHalfMemPalomar⟩)
def midpoint : Strategy := ⟨Measure.dirac middle,by infer_instance⟩
theorem diameter_counterexample {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    (∃ π : Policy, identified (1/8) π = window ∧
      IsGreatest (diamDistances (identified (1/8) π)) (1/4)) ∧
    (∀ N : ℕ, minimax N ζ (1/8) = 1/8) ∧
    worst 0 ζ (1/8) midpoint ≤ 3/16 ∧ (3/16:ℝ) < 1/4 := by sorry
end end MAIS.O2.Example end section
open Set
open scoped BigOperators Classical namespace MAIS.O2.Example noncomputable section
theorem identification_modulus {x y δ : ℝ} {π : Policy} (hx : x ∈ identified δ π)
    (hy : y ∈ identified δ π) : 2*|x-y|/5 ≤ δ := by sorry
end end MAIS.O2.Example end section
open Set
open scoped BigOperators Classical namespace MAIS.O2.Sparse noncomputable section
variable {I W : Type} [Fintype I] [Fintype W]
def supp (p : I → ℝ) : Finset I := Finset.univ.filter (fun i => 0 < p i)
end end MAIS.O2.Sparse end section
open Set
open scoped BigOperators Classical namespace MAIS.O2.Sparse noncomputable section
variable {I W : Type} [Fintype I] [Fintype W]
def base (v : W → ℝ) := ∑ w, max 0 (v w)
def r (v : W → ℝ) (p : W → ℝ) := ∑ w, (max 0 (v w) - p w * v w)
def cube (W : Type) := Icc (0 : W → ℝ) 1
def avg (d : I → W → ℝ) (a : I → ℝ) := fun w => ∑ i, a i * d i w
def dual (d : I → W → ℝ) (a : I → ℝ) := (∑ i, a i * base (d i)) - base (avg d a)
def levels (d : I → W → ℝ) (S : Finset I) :=
  {t : ℝ | ∃ p ∈ cube W, ∀ i ∈ S, r (d i) p ≤ t}
def J (d : I → W → ℝ) (S : Finset I) := sInf (levels d S)
theorem duality [Nonempty I] (d : I → W → ℝ) :
    ∃ a ∈ stdSimplex ℝ I, IsGreatest (dual d '' stdSimplex ℝ I) (dual d a) ∧
      IsLeast (levels d Finset.univ) (dual d a) ∧ J d Finset.univ = dual d a := by sorry
end end MAIS.O2.Sparse end section
open Set
open scoped BigOperators Classical namespace MAIS.O2.Sparse noncomputable section
variable {I W P : Type} [Fintype I] [Fintype W] [Fintype P]
/-- I models, P intervention profiles, W observation outcomes. -/
def mix (D : I → P → W → ℝ) (q : P → ℝ) (i : I) (w : W) :=
  ∑ j, q j * D i j w
theorem theorem1 [Nonempty I] [Nonempty P] (D : I → P → W → ℝ) :
    ∃ q ∈ stdSimplex ℝ P, (supp q).card ≤ Fintype.card W + 1 ∧
      IsMaxOn (fun p => J (mix D p) Finset.univ) (stdSimplex ℝ P) q ∧
      ∃ S : Finset I, S.Nonempty ∧ S.card ≤ Fintype.card W + 1 ∧
        J (mix D q) S = J (mix D q) Finset.univ ∧
        IsLeast (levels (mix D q) S) (J (mix D q) Finset.univ) := by sorry
end end MAIS.O2.Sparse end section
open Set Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Sparse noncomputable section
variable {I W P : Type} [Fintype I] [Fintype W] [Fintype P]
def Rational (p : P → ℝ) : Prop := ∀ i, ∃ r : ℚ, (r:ℝ) = p i
abbrev tasks (P : Type) [Fintype P] := {p : P → ℝ // p ∈ stdSimplex ℝ P ∧ Rational p}
def Common (D : I → P → W → ℝ) (δ : ℝ) : Prop :=
  ∃ π : tasks P → W → ℝ, ∀ t, π t ∈ cube W ∧ ∀ i, r (mix D t.val i) (π t) ≤ δ
def rationalValues (D : I → P → W → ℝ) : Set ℝ :=
  {v | ∃ p ∈ stdSimplex ℝ P, Rational p ∧ (supp p).card ≤ Fintype.card W + 1 ∧
    J (mix D p) Finset.univ = v}
theorem rational_lub [Nonempty I] [Nonempty P] (D : I → P → W → ℝ) :
    ∃ q ∈ stdSimplex ℝ P, (supp q).card ≤ Fintype.card W + 1 ∧
      IsMaxOn (fun p => J (mix D p) Finset.univ) (stdSimplex ℝ P) q ∧
      IsLUB (rationalValues D) (J (mix D q) Finset.univ) := by sorry
theorem common_iff [Nonempty I] [Nonempty P] (D : I → P → W → ℝ) (δ : ℝ) :
    Common D δ ↔ ∀ q ∈ stdSimplex ℝ P, J (mix D q) Finset.univ ≤ δ := by sorry
end end MAIS.O2.Sparse end section
open Set MeasureTheory
open scoped BigOperators Classical namespace MAIS.O2.Radius noncomputable section
abbrev Table (K : Type) := ↥(Icc (0 : K → ℝ) 1)
variable {K : Type} [Fintype K]
end end MAIS.O2.Radius end section
open Set MeasureTheory
open scoped BigOperators Classical ENNReal namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
abbrev Report (K : G → Type) := G × (∀ i, Table (K i))
abbrev Randomized (K : G → Type) := {μ : Measure (Report K) // IsProbabilityMeasure μ}
abbrev Family (K : G → Type) := ∀ i, Set (Table (K i))
def cost (i : G) (x : Table (K i)) (a : Report K) :=
  if a.1 = i then dist (a.2 i) x else 1
def E (μ : Randomized K) (i : G) (x : Table (K i)) :=
  ∫ a, cost i x a ∂μ.val
def bounds (C : Family K) := {t : ℝ | ∃ μ : Randomized K, ∀ i, ∀ x ∈ C i, E μ i x ≤ t}
def radius (C : Family K) := sInf (bounds C)
def weight (C : Family K) (i : G) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  (1-Metric.diam (C i)/2)⁻¹
end end MAIS.O2.Radius end section
open Set MeasureTheory
open scoped BigOperators Classical ENNReal namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
def wt (C : Family K) (i : G) := if (C i).Nonempty then weight C i else 0
def mass (C : Family K) := ∑ i, wt C i
def active (C : Family K) := ∃ i, (C i).Nonempty
def score (C : Family K) := if active C then 1 - (mass C)⁻¹ else 0
section
omit [MeasurableSpace G] [MeasurableSingletonClass G]
abbrev Risk (K : G → Type) := ∀ i, Table (K i) → ℝ
def zeroTable (J : Type) : Table J := ⟨0,le_rfl,fun _ => zero_le_one⟩
end end end MAIS.O2.Radius end section
open Set MeasureTheory
open scoped BigOperators Classical ENNReal namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
theorem ambient {C : Family K} (hc : ∀ i, IsCompact (C i)) (hn : active C) :
    IsLeast (bounds C) (score C) ∧
    radius C = 1 - (∑ i, if (C i).Nonempty then (1-Metric.diam (C i)/2)⁻¹ else 0)⁻¹ := by sorry
def small (C : Family K) := ∀ i, ∃ x y : Table (K i), C i ⊆ {x,y}
omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem thin {C : Family K} (hc : ∀ i, IsCompact (C i)) (hn : active C) :
    ∃ D : Family K, D ≤ C ∧ small D ∧ active D ∧ score D = score C := by sorry
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
abbrev Coin := ↥(Icc (0:ℝ) 1)
abbrev Policy (Q : Type) := Q → Coin
abbrev Payoff (Q : Type) (K : G → Type) := Policy Q → Risk K
abbrev Law (Q : Type) (K : G → Type) := ∀ i, Set (Policy Q × Table (K i))
def freqAt (ζ : ℝ) (π : Policy Q) (q : Q) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  ζ+(1-2*ζ)*(π q : ℝ)
inductive Plan (Q : Type) (K : G → Type) [∀ i, Fintype (K i)] (ζ : ℝ) :
    ℕ → Payoff Q K → Prop where
  | stop (N : ℕ) (μ : Randomized K) : Plan Q K ζ N (fun _ => E μ)
  | ask {N : ℕ} (q : Q) {u v : Payoff Q K} (left : Plan Q K ζ N u)
      (right : Plan Q K ζ N v) :
      Plan Q K ζ (N+1) (fun π i x => (1-freqAt ζ π q)*u π i x + freqAt ζ π q*v π i x)
  | tape {N : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (g : Ω → Payoff Q K)
      (child : ∀ w, Plan Q K ζ N (g w))
      (hi : ∀ π i x, Integrable (fun w => g w π i x) μ) :
      Plan Q K ζ N (fun π i x => ∫ w, g w π i x ∂μ)
def fiber (S : Law Q K) (π : Policy Q) : Family K := fun i => {x | (π,x) ∈ S i}
def ceilings (S : Law Q K) (ζ : ℝ) (N : ℕ) :=
  {t : ℝ | ∃ g : Payoff Q K, Plan Q K ζ N g ∧ ∀ π i x, (π,x) ∈ S i → g π i x ≤ t}
def R (S : Law Q K) (ζ : ℝ) (N : ℕ) := sInf (ceilings S ζ N)
def viable (S : Law Q K) := ∃ π, active (fiber S π)
variable {ζ : ℝ} {N : ℕ} {g : Payoff Q K} {S : Law Q K}
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
abbrev Ask (P : Type) [Fintype P] (W : B → Type) := Σ b, tasks P × W b
abbrev MatrixData (K : G → Type) (P : Type) (W : B → Type) :=
  ∀ i, Table (K i) → ∀ b, P → W b → ℝ
def advantage (A : MatrixData K P W) (b : B) (p : P → ℝ) (i : G)
    (x : Table (K i)) (w : W b) := ∑ j, p j * A i x b j w
def responses (π : Policy (Ask P W)) (b : B) (t : tasks P) (w : W b) : ℝ :=
  (π ⟨b,t,w⟩).val
def legal (A : MatrixData K P W) (δ : ℝ) (π : Policy (Ask P W)) (i : G)
    (x : Table (K i)) : Prop :=
  ∀ b (t : tasks P), r (advantage A b t.val i x) (responses π b t) ≤ δ
def experiment (N : Family K) (A : MatrixData K P W) (δ : ℝ) : Law (Ask P W) K :=
  fun i => {z | z.2 ∈ N i ∧ legal A δ z.1 i z.2}
def atTask (A : MatrixData K P W) (C : Family K) (b : B) (p : P → ℝ) :=
  sInf {t : ℝ | ∃ z ∈ cube (W b), ∀ i, ∀ x ∈ C i, r (advantage A b p i x) z ≤ t}
def commonCosts (A : MatrixData K P W) (C : Family K) :=
  {t : ℝ | ∃ b, ∃ p ∈ stdSimplex ℝ P, atTask A C b p = t}
def D (A : MatrixData K P W) (C : Family K) := sSup (commonCosts A C)
variable {A : MatrixData K P W} {C N : Family K} {δ : ℝ}
omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem compatible_iff [Nonempty B] [Nonempty P] (A : MatrixData K P W)
    (N : Family K) (δ : ℝ) (hc : small C) (hn : active C) :
    (∃ π, C ≤ fiber (experiment N A δ) π) ↔ C ≤ N ∧ D A C ≤ δ := by sorry
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}
def smoothRows (A : MatrixData K P W) :=
  ∀ i b j w, Continuous (fun x : Table (K i) => A i x b j w)
def floorSet (N : Family K) (A : MatrixData K P W) (δ : ℝ) : Set ℝ :=
  {t | ∃ C : Family K, active C ∧ small C ∧ C ≤ N ∧ D A C ≤ δ ∧ radius C = t}
def F (N : Family K) (A : MatrixData K P W) (δ : ℝ) := sSup (floorSet N A δ)
theorem theorem2 [Nonempty G] [Nonempty B] [Nonempty P]
    (hn : ∀ i, IsCompact (N i)) (ha : active N) (hc : smoothRows A)
    (hd : 0 ≤ δ) :
    IsGreatest (floorSet N A δ) (F N A δ) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2),
      (∀ n, F N A δ ≤ R (experiment N A δ) ζ n) ∧
      Tendsto (R (experiment N A δ) ζ) atTop (𝓝 (F N A δ)) := by sorry
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
variable {V B : Type} [Fintype V] [Fintype B]
abbrev Rows (pa : G → V → Finset V) (i : G) := Σ v, (↥(pa i v) → Bool)
abbrev Outcome (obs : B → Finset V) (b : B) := ↥(obs b) → Bool
abbrev Profile (V : Type) := V → Bool → Bool
def factor (p : ℝ) (f : Bool → Bool) (y : Bool) :=
  (if f true = y then p else 0) + (if f false = y then 1-p else 0)
def binary (pa : G → V → Finset V) (obs : B → Finset V)
    (u : (V → Bool) → Bool → ℝ) : MatrixData (Rows pa) (Profile V) (Outcome obs) :=
  fun _ x b f w => ∑ y : V → Bool,
    if (fun v : ↥(obs b) => y v) = w then
      (u y true-u y false) * ∏ v, factor (x.val ⟨v,fun j => y j⟩) (f v) (y v)
    else 0
theorem binary_minimax [Nonempty G] [Nonempty B] (pa : G → V → Finset V)
    (obs : B → Finset V) (u : (V → Bool) → Bool → ℝ)
    (N : Family (Rows pa)) (hn : ∀ i, IsCompact (N i)) (ha : active N)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let A := binary pa obs u
    IsGreatest (floorSet N A δ) (F N A δ) ∧
    ContinuousWithinAt (F N A) (Ici δ) δ ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2),
      (∀ n, F N A δ ≤ R (experiment N A δ) ζ n) ∧
      Tendsto (R (experiment N A δ) ζ) atTop (𝓝 (F N A δ)) := by sorry
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
variable {I J : Type} [Fintype I] [Fintype J]
def mixRow (M : J → I → ℝ) (p : J → ℝ) (i : I) := ∑ j, p j * M j i
def rowBounds (M : J → I → ℝ) := {t : ℝ | ∃ p ∈ stdSimplex ℝ J, ∀ i, mixRow M p i ≤ t}
def value (M : J → I → ℝ) := sInf (rowBounds M)
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}
def Tree (U T : Type) : ℕ → Type
  | 0 => T
  | n+1 => T ⊕ (U × Tree U T n × Tree U T n)
instance treeFinite [Finite U] [Finite T] (n : ℕ) : Finite (Tree U T n) := by
  induction n with
  | zero => rw [Tree]; infer_instance
  | succ n ih => rw [Tree]; infer_instance
instance treeFintype [Finite U] [Finite T] (n : ℕ) : Fintype (Tree U T n) :=
  Fintype.ofFinite _
def game (p : I → U → ℝ) (L : T → I → ℝ) : (n : ℕ) → Tree U T n → I → ℝ
  | 0,t => L t
  | n+1,t => Sum.elim L (fun z => fun i =>
      (1-p i z.1)*game p L n z.2.1 i+p i z.1*game p L n z.2.2 i) t
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}
variable [Fintype U] {S : Law Q K} {Z : Law U K} {v b : ℝ}
def Mesh {E : Type} [MetricSpace E] (C : Set E) (v : ℝ) (s : Finset E) :=
  (∀ x ∈ s, x ∈ C) ∧ ∀ x ∈ C, ∃ y ∈ s, dist x y ≤ v
abbrev Columns (C : ∀ i, Finset (Policy U × Table (K i))) := Σ i, ↥(C i)
abbrev Terminals (D : ∀ i, Finset (Table (K i))) := G × (∀ i, ↥(D i))
def decoded (D : ∀ i, Finset (Table (K i))) (t : Terminals D) : Report K :=
  (t.1,fun i => (t.2 i).val)
variable {C : ∀ i, Finset (Policy U × Table (K i))} {D : ∀ i, Finset (Table (K i))}
def gridMean (ζ : ℝ) (C : ∀ i, Finset (Policy U × Table (K i)))
    (a : Columns C) := freqAt ζ a.2.val.1
def gridLoss (C : ∀ i, Finset (Policy U × Table (K i)))
    (D : ∀ i, Finset (Table (K i))) (t : Terminals D) (a : Columns C) :=
  cost a.1 a.2.val.2 (decoded D t)
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}
variable [Fintype U] {S : Law Q K} {Z : Law U K} {v b : ℝ}
variable {C : ∀ i, Finset (Policy U × Table (K i))} {D : ∀ i, Finset (Table (K i))}
def Vgame (C : ∀ i, Finset (Policy U × Table (K i)))
    (D : ∀ i, Finset (Table (K i))) (ζ : ℝ) (n : ℕ) :=
  value (game (gridMean ζ C) (gridLoss C D) n)
end end MAIS.O2.Radius end section
open Set MAIS.O2.Sparse
open scoped BigOperators Classical namespace MAIS.O2.Radius noncomputable section
variable {P : Type} [Fintype P] {J : ℕ}
abbrev Grid (P : Type) [Fintype P] (J : ℕ) :=
  {g : P → Fin (J+1) // (∑ j, (g j).val) = J}
def hGrid (P : Type) [Fintype P] (J : ℕ) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  (2:ℝ)*Fintype.card P/J
theorem embedGridMemPalomar (hJ : 0 < J) (g : Grid P J) :
    (fun j => (g.val j).val/(J:ℝ)) ∈ stdSimplex ℝ P ∧
    Rational (fun j => (g.val j).val/(J:ℝ)) := by sorry

def embedGrid (hJ : 0 < J) (g : Grid P J) : tasks P :=
  ⟨fun j => (g.val j).val/(J:ℝ), embedGridMemPalomar hJ g⟩
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}
def normalized (N : Family K) (A : MatrixData K P W) :=
  ∀ i, ∀ x ∈ N i, ∀ b j, (∑ w, |A i x b j w|) ≤ 1
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}
variable {J : ℕ} {v : ℝ}
abbrev GridQ (P : Type) [Fintype P] (J : ℕ) (W : B → Type) :=
  Σ b, Grid P J × W b
def entry (p : Policy (GridQ P J W)) (b : B) (g : Grid P J) (w : W b) : ℝ :=
  (p ⟨b,g,w⟩).val
def finiteLaw (N : Family K) (A : MatrixData K P W) (δ : ℝ) (hJ : 0 < J) :
    Law (GridQ P J W) K := fun i =>
  {z | z.2 ∈ N i ∧ ∀ b g,
    r (advantage A b (embedGrid hJ g).val i z.2) (entry z.1 b g) ≤ δ}
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]
variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}
abbrev ColSeq (K : G → Type) (P : Type) [Fintype P] (W : B → Type) :=
   ∀ k : ℕ, ∀ i, Finset (Policy (GridQ P (k+1) W) × Table (K i))
abbrev DataSeq (K : G → Type) := ℕ → ∀ i, Finset (Table (K i))
def meshV (k : ℕ) : ℝ := 1/((k+1:ℕ):ℝ)
def low (P : Type) [Fintype P] (δ : ℝ) (n : ℕ) (k : ℕ) (V : ℝ) :=
  V - meshV k - n*(hGrid P (k+1)/(δ+hGrid P (k+1)))
def high (n k : ℕ) (V : ℝ) := V + ((n:ℝ)+1)*meshV k
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
abbrev ScalarRows : Unit → Type := fun _ => Unit
abbrev Theta := Table Unit
def coord (u : Theta) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  2*u.val () - 1
def interval (B : ℝ) : Family ScalarRows :=
  fun _ => {u | coord u ∈ Icc (-B) B}
def guess : MatrixData ScalarRows (Fin 4) ScalarRows :=
  fun _ u _ j _ => Example.advantage (u.val ()) j
def two (u v : Theta) : Family ScalarRows := fun _ => {u,v}
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
variable {u v : Theta}
def harmonic (x y t : ℝ) := (t-x)*(y-t)/((y-x)*(1+|t|))
theorem equation3 (huv : coord u < coord v) :
    IsGreatest (harmonic (coord u) (coord v) '' Icc (coord u) (coord v))
      (D guess (two u v)) := by sorry
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
def cut (B : ℝ) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  B/(B+2)
def lowWidth (B δ : ℝ) := 4*(1+B)*δ/(1+δ)^2
def highWidth (B δ : ℝ) := B^2/(B-δ)
def width (B δ : ℝ) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  if δ ≤ cut B then lowWidth B δ
  else if δ < B/2 then highWidth B δ else 2*B
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
theorem phase_limit (hb : 0 < B) (hu : B < 1) (hd : 0 ≤ δ)
    {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    (∀ n, width B δ/4 ≤ R (experiment (interval B) guess δ) ζ n) ∧
    Tendsto (R (experiment (interval B) guess δ) ζ) atTop (𝓝 (width B δ/4)) := by sorry
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology ENat namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
def sampleCount (B ε δ ζ : ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, R (experiment (interval B) guess δ) ζ n ≤ ε ∧ m = n}
theorem phase_large (hb : 0 < B) (hu : B < 1) (hd : B/2 ≤ δ)
    {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    F (interval B) guess δ = B/2 ∧
    (∀ n, R (experiment (interval B) guess δ) ζ n = B/2) ∧
    sampleCount B (F (interval B) guess δ) δ ζ = 0 := by sorry
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
theorem thirtyOne : R (experiment (interval (1/2)) guess (1/5)) 0 31 = 5/24 := by sorry
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}
variable {C : Type} [Fintype C] {h b B : ℝ}
def faithful (i : G) (x : Table (K i)) : Report K :=
  (i,fun j => if e : j = i then e.symm ▸ x else zeroTable _)
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}
open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}
def local_id (N : Family K) (A : MatrixData K P W) (L d : ℝ) : Prop :=
  ∀ i, ∀ x ∈ N i, ∀ j, ∀ y ∈ N j, ∀ η ∈ Icc (0:ℝ) d, ∀ π,
    legal A η π i x → legal A η π j y → cost j y (faithful i x) ≤ L*η
def inverseConst (Z L d : ℝ) := Z*max L (max (1/d) 1)
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}
open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}
def hardAnchors (N : Family K) (A : MatrixData K P W) (lam : ℝ) : Prop :=
  ∀ b w, ∃ (k l : P) (u v : ℝ), u ≤ -lam ∧ lam ≤ v ∧
    ∀ i, ∀ x ∈ N i, A i x b k w = u ∧ A i x b l w = v
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
variable {r u ζ : ℝ}
theorem phase_middle (hb : 0 < B) (hu : B < 1) (hδ : cut B ≤ δ) (hd : δ < B/2) :
    ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Icc (0:ℝ) g, ∀ ζ ∈ Ico (0:ℝ) (1/2),
      ∃ n : ℕ, IsLeast {m : ℕ | R (experiment (interval B) guess δ) ζ m ≤
        F (interval B) guess δ+γ} n ∧
        c/(1-2*ζ)^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C/(1-2*ζ)^2 := by sorry
end end MAIS.O2.Scalar end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
theorem phase_small (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) (hl : δ < cut B) :
    let f := F (interval B) guess δ
    (∀ ζ ∈ Ico (0:ℝ) (1/2), sampleCount B f δ ζ = ⊤ ∧
      ∀ n : ℕ, f < R (experiment (interval B) guess δ) ζ n) ∧
    ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Ioc (0:ℝ) g, ∀ ζ ∈ Ico (0:ℝ) (1/2),
      ∃ n : ℕ, IsLeast {m : ℕ | R (experiment (interval B) guess δ) ζ m ≤ f+γ} n ∧
        c*Real.log (1/γ)/(1-2*ζ)^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*Real.log (1/γ)/(1-2*ζ)^2 := by sorry
end end MAIS.O2.Scalar end section
open MAIS.O2.Radius MAIS.O2.Sparse Set MeasureTheory Filter
open scoped Classical Topology namespace IndependentCPT noncomputable section
variable {V G : Type} [Fintype V] [Fintype G]
variable {pa : G → V → Finset V} {i : G}
variable {B : Type} [Fintype B]
omit [Fintype B] in
theorem normalized_DAG (pa : G → V → Finset V) (obs : B → Finset V)
    (u : (V → Bool) → Bool → ℝ)
    (hrank : ∀ i, ∃ rank : V → ℕ, ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (hu : ∀ y, |u y true - u y false| ≤ 1)
    (N : Family (Rows pa)) : normalized N (binary pa obs u) := by sorry
end end IndependentCPT end section
open MAIS.O2.Radius MAIS.O2.Sparse Set MeasureTheory Filter
open scoped Classical Topology namespace IndependentAdaptive noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {K : G → Type} [∀ i, Fintype (K i)] {Q : Type}
def losses (S : Law Q K) (u : Payoff Q K) :=
  {c : ℝ | ∃ π i x, (π,x) ∈ S i ∧ u π i x = c}
def risks (S : Law Q K) (ζ : ℝ) (n : ℕ) :=
  {c : ℝ | ∃ g, Plan Q K ζ n g ∧ sSup (losses S g) = c}
def minimax (S : Law Q K) (ζ : ℝ) (n : ℕ) := sInf (risks S ζ n)
theorem exactly [Nonempty G] (S : Law Q K) (hs : viable S)
    (ζ : ℝ) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :
    minimax S ζ n = R S ζ n := by sorry
def formula (C : Family K) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  
  1 - (∑ i, if (C i).Nonempty then (1 - Metric.diam (C i)/2)⁻¹ else 0)⁻¹
variable {B V : Type} [Fintype B] [Fintype V]
def candidates (N : Family K) {P : Type} [Fintype P] {W : B → Type} [∀ b, Fintype (W b)]
    (A : MatrixData K P W) (δ : ℝ) :=
  {z : ℝ | ∃ C : Family K, (∃ i x, x ∈ C i) ∧
    (∀ i, ∃ a b : Table (K i), C i ⊆ {a,b}) ∧ (∀ i, C i ⊆ N i) ∧ D A C ≤ δ ∧ formula C = z}
theorem endpoint [Nonempty G] [Nonempty B] (pa : G → V → Finset V)
    (obs : B → Finset V) (u : (V → Bool) → Bool → ℝ)
    (N : Family (Rows pa)) (hc : ∀ i, IsCompact (N i)) (hn : ∃ i x, x ∈ N i)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let A := binary pa obs u
    ∃ t, IsGreatest (candidates N A δ) t ∧
      ∀ ζ ∈ Ico (0:ℝ) (1/2),
        (∀ n, t ≤ minimax (experiment N A δ) ζ n) ∧
        Tendsto (minimax (experiment N A δ) ζ) atTop (𝓝 t) := by sorry
end end IndependentAdaptive end section
open MAIS.O2.Radius MAIS.O2.Sparse Set MeasureTheory Filter
open scoped Classical Topology namespace IndependentCPT noncomputable section
variable {V B G : Type} [Fintype V] [Fintype B] [Fintype G] [Nonempty G]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  {pa : G → V → Finset V} {obs : B → Finset V} {u : (V → Bool) → Bool → ℝ}
  {N : Family (Rows pa)} {δ ζ : ℝ}
open IndependentAdaptive
theorem profile_mesh (V : Type) [Fintype V] (J : ℕ) :
    hGrid (Profile V) J = 2 * (4:ℝ)^Fintype.card V / J := by sorry
def Certified {K : G → Type} [∀ i, Fintype (K i)] {P : Type} [Fintype P]
   {W : B → Type} [∀ b, Fintype (W b)] (M : Family K) (A : MatrixData K P W) (δ : ℝ) : Prop :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  
  (∀ (J : ℕ) (v : ℝ) (hJ : 0 < J), 0 < v →
    ∃ (C : ∀ i, Finset (Policy (GridQ P J W) × Table (K i)))
      (D : ∀ i, Finset (Table (K i))),
    (∀ i, Mesh (finiteLaw M A δ hJ i) v (C i)) ∧
    (∀ i, Mesh univ v (D i)) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      let h := hGrid P J
      let r := minimax (experiment M A δ) ζ n
      Vgame C D ζ n - v - n*(h/(δ+h)) ≤ r ∧ r ≤ Vgame C D ζ n + ((n:ℝ)+1)*v) ∧
  (∃ (C : ColSeq K P W) (D : DataSeq K),
      (∀ k i, Mesh (finiteLaw M A δ (Nat.succ_pos k) i) (meshV k) (C k i)) ∧
      (∀ k i, Mesh univ (meshV k) (D k i)) ∧
      ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
        let vals := fun k => Vgame (C k) (D k) ζ n
        let r := minimax (experiment M A δ) ζ n
        Tendsto vals atTop (𝓝 r) ∧ ∀ t,
          (r < t ↔ ∃ k, high n k (vals k) < t) ∧
          (t < r ↔ ∃ k, t < low P δ n k (vals k)))
theorem original_grid
    (hrank : ∀ i, ∃ rank : V → ℕ, ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (hu : ∀ y, |u y true - u y false| ≤ 1)
    (ha : active N) (hd : 0 < δ) :
    Certified N (binary pa obs u) δ := by sorry
theorem zero_right (obs : B → Finset V) (u : (V → Bool) → Bool → ℝ)
    (hc : ∀ i, IsCompact (N i)) (ha : active N)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :
    ContinuousWithinAt (fun e => minimax (experiment N (binary pa obs u) e) ζ n) (Ici 0) 0 := by sorry
end end IndependentCPT end section
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology namespace MAIS.O2.Radius noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}
open IndependentAdaptive IndependentCPT
variable {V : Type} [Fintype V] {ρ lam L d α : ℝ}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] {W : B → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K}
omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [∀ i, Fintype (K i)] in
theorem mixture_norm (ha : normalized N A) (i : G) {x : Table (K i)} (hx : x ∈ N i)
    (b : B) {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P) :
    ∑ w, |advantage A b q i x w| ≤ 1 := by sorry
omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem eq1_lipschitz (ha : normalized N A) (i : G) {x : Table (K i)} (hx : x ∈ N i)
    (b : B) {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P)
    (q' : P → ℝ) {p : W b → ℝ} (hp : p ∈ cube (W b)) (p' : W b → ℝ) :
    |r (advantage A b q i x) p - r (advantage A b q' i x) p| ≤ (∑ j, |q j-q' j|) ∧
    |r (advantage A b q i x) p - r (advantage A b q i x) p'| ≤ dist p p' := by sorry
def boxInside (N : Family K) (ρ : ℝ) : Prop :=
  ∃ (i : G) (J : Finset (K i)) (x : Table (K i)), J.Nonempty ∧
    (∀ k ∈ J, x.val k+ρ ≤ 1) ∧
    ∀ y : Table (K i), (∀ k ∉ J, y.val k = x.val k) →
      (∀ k ∈ J, y.val k ∈ Icc (x.val k) (x.val k+ρ)) → y ∈ N i
def masks (O : Finset V) (b : ↥O.powerset) := b.val
theorem original_rates [Nonempty G] (pa : G → V → Finset V) (O : Finset V)
    (u : (V → Bool) → Bool → ℝ) (N : Family (Rows pa))
    (hrank : ∀ i, ∃ rank : V → ℕ, ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (hU : ∀ y, |u y true - u y false| ≤ 1)
    (ha : hardAnchors N (binary pa (masks O) u) lam)
    (hi : local_id N (binary pa (masks O) u) L d) (hd : 0 < d)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1)
    (hs : boxInside N ρ) (hρ : 0 < ρ) :
    let A := binary pa (masks O) u
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ δ : ℝ, 0 ≤ δ →
      1024*inverseConst (2^O.card) L d*δ/α ≤ ε →
      ∀ ζ ∈ Ico (0:ℝ) (1/2), ∃ n : ℕ,
        IsLeast {n : ℕ | minimax (experiment N A δ) ζ n ≤ ε} n ∧
        Real.log (1/ε)/2 ≤ n*(1-2*ζ)^2 ∧
        (n:ℝ)*(1-2*ζ)^2 ≤ 219*(4^Fintype.card V * 3^O.card)*Real.log (1/ε) := by sorry
end end MAIS.O2.Radius end section
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology namespace MAIS.O2.Scalar noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse
variable {x y t a c δ B : ℝ}
open scoped ENat
theorem theorem3 (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) :
    let f := F (interval B) guess δ
    let Z := Ico (0:ℝ) (1/2)
    f = width B δ / 4 ∧
    (δ < B/(B+2) →
      (∀ ζ ∈ Z, sampleCount B f δ ζ = ⊤) ∧
      ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Ioc (0:ℝ) g, ∀ ζ ∈ Z, ∃ n : ℕ,
        sampleCount B (f+γ) δ ζ = n ∧ c*Real.log (1/γ)/(1-2*ζ)^2 ≤ (n:ℝ) ∧
          (n:ℝ) ≤ C*Real.log (1/γ)/(1-2*ζ)^2) ∧
    (B/(B+2) ≤ δ → δ < B/2 →
      ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Icc (0:ℝ) g, ∀ ζ ∈ Z, ∃ n : ℕ,
        sampleCount B (f+γ) δ ζ = n ∧ c/(1-2*ζ)^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C/(1-2*ζ)^2) ∧
    (B/2 ≤ δ → ∀ ζ ∈ Z, sampleCount B f δ ζ = 0) := by sorry
end end MAIS.O2.Scalar end
