module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Spectral approximation by component menus

Chapter 8 of *Structural Competition in Computation*, second edition.
The policies are defined from the connected components of the actual maps.
The rank-one sum, its raw coordinates and the polynomial calculus on Hermitian
matrices need different parameter spaces. The norm used on the target is
specified before evaluating the error. The final statements separate the
sufficient sequential law for spacing from the threshold assumptions.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
/-! ## From components to finite menus -/
namespace StructureCompetition
section
variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
/-- Every neighborhood maps to a neighborhood relative to the closed output set. -/
def IsOpenAtInTarget (f : P → X) (p : P) : Prop :=
  ∀ U ∈ nhds p, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))
/-- Points of relative openness of the map. -/
def openLocus (f : P → X) : Set P :=
  { p | IsOpenAtInTarget f p }
/-- The interior of the pointwise open locus. -/
def robustLocus (f : P → X) : Set P :=
  interior (openLocus f)
/-- Restrict the domain to a subset while keeping the original closed output space. -/
def restrictToTarget (f : P → X) (U : Set P) (p : U) : closure (Set.range f) :=
  ⟨f p.1, subset_closure (Set.mem_range_self p.1)⟩
/-- One connected component of the robust locus, viewed in the original parameter space. -/
def componentSet (f : P → X) (c : ConnectedComponents (robustLocus f)) : Set P :=
  { p | ∃ hp : p ∈ robustLocus f, ConnectedComponents.mk ⟨p, hp⟩ = c }
/-- Union of all restrictions that are open maps to the original closed output space. -/
def stableCore (f : P → X) : Set P :=
  ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S
/-- A connected component of the stable core viewed in the original space. -/
def stableComponentSet (f : P → X) (c : ConnectedComponents (stableCore f)) : Set P :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
end
section
variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}
/-- Closed set of outputs attainable by one strategy. -/
def closedAttainable (S : ι → Set X) (h : ι) : Set X :=
  closure (S h)
/-- Closure of the union of all outputs. -/
def globalClosure (S : ι → Set X) : Set X :=
  closure (⋃ h, S h)
/-- Distance from the target point to the closed outputs of one strategy. -/
noncomputable def strategyErr (S : ι → Set X) (h : ι) (x : X) : ℝ :=
  Metric.infDist x (closedAttainable S h)
/-- Best pointwise error among the chosen strategies. -/
noncomputable def menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) (x : X) : ℝ :=
  T.inf' hT (fun h => strategyErr S h x)
/-- Worst pointwise error over the target set. -/
noncomputable def menuErr (S : ι → Set X) (K : Set X) (T : Finset ι) (hT : T.Nonempty) : ℝ :=
  sSup (menuPointErr S T hT '' K)
/-- Infimum of worst errors over nonempty menus of at most the prescribed size. -/
noncomputable def W (S : ι → Set X) (K : Set X) (j : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT }
/-- Worst distance to the closed union, allowing free choice of strategy. -/
noncomputable def W_inf (S : ι → Set X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (globalClosure S)) '' K)
end
section
variable {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
/-- Finite-menu error with robust components as strategies. -/
noncomputable def W_R (f : P → X) (K : Set X) (j : ℕ) : ℝ :=
  W (fun c => f '' componentSet f c) K j
/-- Finite-menu error with stable components as strategies. -/
noncomputable def W_M (f : P → X) (K : Set X) (j : ℕ) : ℝ :=
  W (fun c => f '' stableComponentSet f c) K j
/-- Adaptive error using the robust components. -/
noncomputable def W_inf_R (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' componentSet f c) K
/-- Adaptive error using the stable components. -/
noncomputable def W_inf_M (f : P → X) (K : Set X) : ℝ :=
  W_inf (fun c => f '' stableComponentSet f c) K
/-- Worst distance to the closure of the original output set. -/
noncomputable def W_inf_target (f : P → X) (K : Set X) : ℝ :=
  sSup ((fun x => Metric.infDist x (closure (Set.range f))) '' K)
end
/-! ## Arbitrary real norms -/
/-- A real norm specified by its function, subadditivity, homogeneity and definiteness. -/
structure RealNorm (X : Type*) [AddCommGroup X] [Module ℝ X] where
  toFun : X → ℝ
  map_add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y
  map_smul' : ∀ (c : ℝ) (x : X), toFun (c • x) = |c| * toFun x
  eq_zero_of_map_eq_zero' : ∀ x : X, toFun x = 0 → x = 0
namespace RealNorm
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
instance : CoeFun (RealNorm X) (fun _ => X → ℝ) := ⟨RealNorm.toFun⟩
lemma map_zero (N : RealNorm X) : N 0 = 0 := by
  have h := N.map_smul' 0 0
  simp at h
  exact h
lemma map_neg (N : RealNorm X) (x : X) : N (-x) = N x := by
  have h := N.map_smul' (-1) x
  simp at h
  exact h
lemma nonneg (N : RealNorm X) (x : X) : 0 ≤ N x := by
  have h : N (x + (-x)) ≤ N x + N (-x) := N.map_add_le' x (-x)
  rw [add_neg_cancel, N.map_zero, N.map_neg] at h
  linarith
end RealNorm
/-- The same real vector space endowed with the chosen norm. -/
def WithNorm {X : Type*} [AddCommGroup X] [Module ℝ X] (_N : RealNorm X) : Type _ := X
namespace WithNorm
variable {X : Type*} [AddCommGroup X] [Module ℝ X] (N : RealNorm X)
/-- Identity equivalence into the renormed space. -/
def ofX : X ≃ WithNorm N := Equiv.refl X
/-- Identity equivalence back to the original space. -/
def toX : WithNorm N ≃ X := Equiv.refl X
instance : AddCommGroup (WithNorm N) := inferInstanceAs (AddCommGroup X)
instance : Module ℝ (WithNorm N) := inferInstanceAs (Module ℝ X)
instance : Norm (WithNorm N) := ⟨fun x => N (toX N x)⟩
theorem core : NormedSpace.Core ℝ (WithNorm N) where
  norm_nonneg x := N.nonneg (toX N x)
  norm_eq_zero_iff x := ⟨N.eq_zero_of_map_eq_zero' (toX N x), fun h => h ▸ N.map_zero⟩
  norm_smul c x := by
    change N (c • toX N x) = |c| * N (toX N x)
    exact N.map_smul' c (toX N x)
  norm_triangle x y := N.map_add_le' (toX N x) (toX N y)
noncomputable instance : NormedAddCommGroup (WithNorm N) :=
  NormedAddCommGroup.ofCore (core N)
noncomputable instance : NormedSpace ℝ (WithNorm N) :=
  NormedSpace.ofCore (core N)
/-- Budgeted error on the unit sphere for the chosen norm. -/
noncomputable def W_norm {ι : Type*} (B : ι → Set X) (j : ℕ) : ℝ :=
  W (fun h => ofX N '' B h) (Metric.sphere (0 : WithNorm N) 1) j
/-- Adaptive error on the unit sphere for the chosen norm. -/
noncomputable def W_inf_norm {ι : Type*} (B : ι → Set X) : ℝ :=
  W_inf (fun h => ofX N '' B h) (Metric.sphere (0 : WithNorm N) 1)
end WithNorm
end StructureCompetition
/-! ## Semialgebraic presentations -/
namespace StructureCompetition.RealProjection
open Set Filter Topology
/-- Two real values have identical strict positive and negative tests. -/
def SameSign (a b : ℝ) := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)
section
variable {R : Type*} [CommRing R]
/-- The ring morphisms give the same sign for each member of the finite test set. -/
def Agrees (S : Finset R) (x y : R →+* ℝ) :=
  ∀ r ∈ S, SameSign (x r) (y r)
end
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
/-- Polynomial functions generated by constants and real linear forms under sums and products. -/
inductive IsPoly : (E → ℝ) → Prop
  | const (c : ℝ) : IsPoly (fun _ => c)
  | linear (f : E →ₗ[ℝ] ℝ) : IsPoly f
  | add {f g : E → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x)
  | mul {f g : E → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x)
/-- The subalgebra of polynomial functions. -/
def polynomials (E : Type*) [AddCommGroup E] [Module ℝ E] : Subalgebra ℝ (E → ℝ) where
  carrier := {f | IsPoly f}
  add_mem' hf hg := IsPoly.add hf hg
  mul_mem' hf hg := IsPoly.mul hf hg
  zero_mem' := IsPoly.const 0
  one_mem' := IsPoly.const 1
  algebraMap_mem' c := IsPoly.const c
/-- The underlying ring of polynomial functions. -/
abbrev PolyRing (E : Type*) [AddCommGroup E] [Module ℝ E] := ↥(polynomials E)
/-- Evaluation of a polynomial function at a point. -/
def point (x : E) : PolyRing E →+* ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
/-- A predicate determined by the signs of finitely many polynomial functions. -/
def Semi (P : E → Prop) := ∃ S : Finset (PolyRing E),
  ∀ x y, Agrees S (point x) (point y) → (P x ↔ P y)
end StructureCompetition.RealProjection
namespace StructureCompetition.SemiGeometry
open RealProjection Set Topology
/-- Finite-dimensional real coordinate space with its product topology. -/
abbrev Model (n : ℕ) := Fin n → ℝ
section
variable {E F P : Type*}
/-- Graph of the output map with the source embedded in coordinates, output first. -/
def Diagram {P E F : Type*} (e : P → E) (f : P → F) : Set (F × E) :=
  Set.range (fun p => (f p,e p))
variable {Q : Type*}
/-- Continuous surjection having a semialgebraic diagram in some embedded coordinate model. -/
def Presents {P Q E : Type*} [TopologicalSpace Q] [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : P → E) (q : Q → P) :=
  Continuous q ∧ Function.Surjective q ∧ ∃ (n : ℕ) (a : Q → Model n),
    IsEmbedding a ∧ Semi (fun z => z ∈ Diagram a (e ∘ q))
end
end StructureCompetition.SemiGeometry
/-! ## Adaptive errors under changes of presentation -/
namespace StructureCompetition.ChapterEight
open Set Filter Topology
variable {P Q Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [PseudoMetricSpace Y]
/-- Both adaptive errors after a continuous surjection equal the error for the original target when the two density hypotheses hold. -/
theorem adaptive_component_errors (f : P → Y) (q : Q → P) (hf : Continuous f)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hR : Dense (q '' robustLocus q))
    (hF : closure (f '' robustLocus f) = closure (range f)) (K : Set Y) :
    W_inf_R (f ∘ q) K = W_inf_target f K ∧
    W_inf_M (f ∘ q) K = W_inf_target f K := by sorry
/-- A finite cover of the original image by closed component outputs suffices for the image density hypothesis. -/
theorem dense_of_component_cover (f : P → Y) (T : Finset (ConnectedComponents (robustLocus f)))
    (hT : range f ⊆ ⋃ c ∈ T, closure (f '' componentSet f c)) :
    closure (f '' robustLocus f) = closure (range f) := by sorry
end StructureCompetition.ChapterEight
/-! ## Effective and raw rank-one sums -/
namespace StructureCompetition
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
open Matrix
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
/-- Real submodule of Hermitian matrices over the chosen real or complex scalar field. -/
def hermSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) where
  carrier := { A | A.IsHermitian }
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r A hA := by
    change Matrix.IsHermitian (r • A)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
/-- The Hermitian subspace with the induced topology. -/
abbrev HermMat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := hermSubmodule 𝕜 n
namespace HermMat
/-- Hermitian outer product of a vector with itself, including the zero case. -/
def rankOne (u : Fin n → 𝕜) : HermMat 𝕜 n :=
  ⟨Matrix.vecMulVec u (star u), by
    change Matrix.IsHermitian (Matrix.vecMulVec u (star u))
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]⟩
/-- Eigenvalues of a Hermitian matrix in descending order with multiplicities. -/
noncomputable def eigDesc (Y : HermMat 𝕜 n) (k : Fin n) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) k
end HermMat
/-- A Hermitian summand of rank at most one, with no positivity constraint. -/
abbrev RankOneAtom (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  { A : HermMat 𝕜 n // Matrix.rank A.1 ≤ 1 }
namespace RankOneAtom
/-- Sum the ordered tuple of effective atoms. -/
noncomputable def effMap (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) (A : Fin m → RankOneAtom 𝕜 n) : HermMat 𝕜 n :=
  ∑ i : Fin m, (A i).1
/-- The closure of the image of one robust component of the effective map. -/
noncomputable def outputs (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ)
    (c : ConnectedComponents (robustLocus (effMap 𝕜 n m))) : Set (HermMat 𝕜 n) :=
  closure (effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) c)
/-- Unrestricted real weights and column vectors, including columns with zero weight. -/
abbrev Raw (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) := Fin m → ℝ × (Fin n → 𝕜)
/-- From two atoms up to the ambient matrix size, the number of robust components is two to the number of atoms. -/
theorem component_count (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n) :
    Nat.card (ConnectedComponents (robustLocus (effMap 𝕜 n m))) = 2 ^ m := by sorry
end RankOneAtom
end StructureCompetition
/-! ## Odd-degree matrix polynomials -/
namespace StructureCompetition.MatrixPolynomial
open Matrix Polynomial Set Filter Topology Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ENNReal
/-- A real odd-degree polynomial with positive leading coefficient. -/
structure OddPosLeadPoly where
  p : ℝ[X]
  odd_deg : Odd p.natDegree
  pos_lead : 0 < p.leadingCoeff
/-- A nonempty closed real interval with possibly infinite endpoints. -/
structure ClosedInterval where
  lo : EReal
  hi : EReal
  le : lo ≤ hi
  lo_lt_top : lo < ⊤
  bot_lt_hi : ⊥ < hi
namespace ClosedInterval
/-- Real points between the two endpoints, inclusive. -/
def toSet (I : ClosedInterval) : Set ℝ :=
  { x : ℝ | I.lo ≤ (x : EReal) ∧ (x : EReal) ≤ I.hi }
/-- Move the endpoints apart by the nonnegative tolerance. -/
noncomputable def enlarge (I : ClosedInterval) (δ : ℝ) (hδ : 0 ≤ δ) : ClosedInterval where
  lo := I.lo + ((-δ : ℝ) : EReal)
  hi := I.hi + (δ : EReal)
  le := by
    have h1 : I.lo + ((-δ : ℝ) : EReal) ≤ I.lo := by
      have hneg : ((-δ : ℝ) : EReal) ≤ (0 : EReal) :=
        EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hδ)
      simpa using add_le_add_right hneg I.lo
    have h2 : I.lo ≤ I.hi + (δ : EReal) := by
      have hpos : (0 : EReal) ≤ (δ : EReal) := EReal.coe_le_coe_iff.mpr hδ
      exact I.le.trans (by simpa using add_le_add_right hpos I.hi)
    exact h1.trans h2
  lo_lt_top := by
    cases h : I.lo with
    | bot => simp
    | top => exact absurd h (ne_of_lt I.lo_lt_top)
    | coe r =>
      rw [← EReal.coe_add]
      exact EReal.coe_lt_top _
  bot_lt_hi := by
    cases h : I.hi with
    | bot => exact absurd h (ne_of_gt I.bot_lt_hi)
    | top => simp
    | coe r =>
      rw [← EReal.coe_add]
      exact EReal.bot_lt_coe _
end ClosedInterval
/-- The selected intervals cover the prescribed set. -/
def IsIntervalCover {ι : Type*} (F : ι → ClosedInterval) (S : Set ℝ) (T : Finset ι) : Prop :=
  S ⊆ ⋃ i ∈ T, (F i).toSet
/-- Minimum cardinality among finite interval covers when a cover exists. -/
noncomputable def minCoverCount {ι : Type*} [Fintype ι]
    (F : ι → ClosedInterval) (S : Set ℝ) : ℕ :=
  sInf { k : ℕ | ∃ T : Finset ι, T.card = k ∧ IsIntervalCover F S T }
namespace OddPosLeadPoly
lemma degree_pos (P : OddPosLeadPoly) : 0 < P.p.natDegree := by
  exact P.odd_deg.pos
lemma deriv_eq_zero_of_isLocalExtr (P : OddPosLeadPoly) {c : ℝ}
    (hc : IsLocalExtr P.p.eval c) : P.p.derivative.eval c = 0 :=
  hc.hasDerivAt_eq_zero (P.p.hasDerivAt c)
lemma deriv_ne_zero (P : OddPosLeadPoly) : P.p.derivative ≠ 0 := by
  intro h
  have hdeg : P.p.natDegree = 0 := Polynomial.derivative_eq_zero.mp h
  exact Nat.ne_of_gt P.degree_pos hdeg
lemma finite_localExtr (P : OddPosLeadPoly) :
    { c : ℝ | IsLocalExtr P.p.eval c }.Finite := by
  have hsub : { c : ℝ | IsLocalExtr P.p.eval c } ⊆ (P.p.derivative.roots.toFinset : Set ℝ) := by
    intro c hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots P.deriv_ne_zero]
    exact P.deriv_eq_zero_of_isLocalExtr hc
  exact (Finset.finite_toSet _).subset hsub
/-- Locations of all local extrema. -/
noncomputable def extrFinset (P : OddPosLeadPoly) : Finset ℝ :=
  P.finite_localExtr.toFinset
/-- Number of local extrema. -/
noncomputable def numExtr (P : OddPosLeadPoly) : ℕ := P.extrFinset.card
/-- Increasing enumeration of the extrema. -/
noncomputable def extrPt (P : OddPosLeadPoly) : Fin P.numExtr ↪o ℝ :=
  P.extrFinset.orderEmbOfFin rfl
/-- Closed range on one interval cut out by successive extrema, with unbounded branches at the ends. -/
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
/-- Minimum number of closed branch ranges that cover the real line. -/
noncomputable def tau (P : OddPosLeadPoly) : ℕ :=
  minCoverCount P.closedRange Set.univ
end OddPosLeadPoly
/- The operator-norm and entrywise-norm models in the original development live
in separate files. We spell out their small closure proofs so both models keep
the original Lean names after consolidation. The second proof rewrites the
conjugate transpose of r • A using Aᴴ = A and the reality of the scalar. -/
set_option linter.auxLemma false
theorem hermitianSubmodule._proof_3 (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    type_of% (hermSubmodule._proof_3 𝕜 n) := Matrix.isHermitian_zero
section
universe u_1
theorem hermitianSubmodule._proof_1 (𝕜 : Type u_1) [RCLike 𝕜] (n : ℕ) :
    type_of% (hermSubmodule._proof_1 𝕜 n) := fun r A hA => by
  change (r • A).IsHermitian
  exact @Eq.mpr _ (@Eq.{u_1+1} _ (r • A)ᴴ (r • A))
    (id (congrArg (fun a => a) (Matrix.IsHermitian.eq_1 (r • A))))
    (Eq.mpr (id (congrArg (fun a => @Eq.{u_1+1} _ a (r • A)) (Matrix.conjTranspose_smul r A)))
      (Eq.mpr (id (congrArg (fun a => @Eq.{u_1+1} _ (star r • a) (r • A)) hA.eq))
        (Eq.mpr (id (congrArg (fun a => @Eq.{u_1+1} _ (a • A) (r • A)) (star_trivial r)))
          (@Eq.refl.{u_1+1} _ (r • A)))))
end
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
/-- Hermitian matrices with the Euclidean operator norm metric. -/
abbrev HermitianMat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  { A : Matrix (Fin n) (Fin n) 𝕜 // A.IsHermitian }
namespace HermitianMat
/-- Reverse the index order of the eigenvalue list. -/
def sortedEquiv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  (finCongr (Fintype.card_fin n)).trans Fin.revPerm
theorem sortedEig._proof_1 (A : HermitianMat 𝕜 n) : A.1.IsHermitian := A.2
/-- Eigenvalues in increasing order with multiplicity. -/
noncomputable def sortedEig (A : HermitianMat 𝕜 n) (i : Fin n) : ℝ :=
  (sortedEig._proof_1 A).eigenvalues₀ ((sortedEquiv n).symm i)
end HermitianMat
/-- Polynomial evaluation on a Hermitian matrix after extension of scalar coefficients. -/
noncomputable def matPoly (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) : HermitianMat 𝕜 n :=
  ⟨Polynomial.aeval A.1 (P.p.map (algebraMap ℝ 𝕜)), by
    rw [Matrix.IsHermitian]
    have hstar : ∀ q : ℝ[X], (Polynomial.aeval A.1 (q.map (algebraMap ℝ 𝕜)))ᴴ =
        Polynomial.aeval A.1 (q.map (algebraMap ℝ 𝕜)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [Polynomial.map_add, map_add, Matrix.conjTranspose_add, ih1, ih2]
      | monomial k r =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, A.2.eq]
        simp [RCLike.star_def]
    exact hstar P.p⟩
instance : Zero (HermitianMat 𝕜 n) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩
/-- The image of a robust component under matrix polynomial evaluation. -/
noncomputable def compOutputs (P : OddPosLeadPoly) :
    ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)) → Set (HermitianMat 𝕜 n) :=
  fun c => matPoly P '' componentSet (matPoly P) c
/-- The scalar branch intervals enlarged by the stated tolerance. -/
noncomputable def enlargedRanges (P : OddPosLeadPoly) (δ : ℝ) (hδ : 0 ≤ δ) :
    Fin (P.numExtr + 1) → ClosedInterval :=
  fun k => (P.closedRange k).enlarge δ hδ
/-- Least number of enlarged scalar branch ranges covering the interval of radius R. -/
noncomputable abbrev tauBall (P : OddPosLeadPoly) (R δ : ℝ) (hδ : 0 ≤ δ) : ℕ :=
  minCoverCount (enlargedRanges P δ hδ) (Set.Icc (-R) R)
/-- Distinct inclusion-maximal closures among the actual component outputs. -/
def OddPosLeadPoly.maximalClosedOutputs (P : OddPosLeadPoly) (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Set (Set (HermitianMat 𝕜 n)) :=
  {B | Maximal (· ∈ Set.range fun c => closure (compOutputs (𝕜 := 𝕜) (n := n) P c)) B}
/-- The minimum number of maximal closed outputs covering all Hermitian matrices is the indicated multiset coefficient. -/
theorem OddPosLeadPoly.minimum_cover_maximalClosedOutputs (P : OddPosLeadPoly)
    (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsLeast {j : ℕ | ∃ T : Finset (Set (HermitianMat 𝕜 n)),
      (T : Set (Set (HermitianMat 𝕜 n))) ⊆ P.maximalClosedOutputs 𝕜 n ∧ ⋃₀ (T : Set (Set (HermitianMat 𝕜 n))) = Set.univ ∧ T.card = j}
      (Nat.choose (n + P.tau - 1) n) := by sorry
open scoped Matrix ComplexOrder
/-- Hermitian real submodule, here inheriting the operator norm. -/
def hermitianSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) where
  carrier := {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian}
  add_mem' ha hb := Matrix.IsHermitian.add ha hb
  zero_mem' := hermitianSubmodule._proof_3 𝕜 n
  smul_mem' r A hA := hermitianSubmodule._proof_1 𝕜 n r A hA
noncomputable instance instNormedSpaceRealHermitianSubmodule {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    NormedSpace ℝ (hermitianSubmodule 𝕜 n) where
  norm_smul_le r A := by
    change ‖r • A.1‖ ≤ ‖r‖ * ‖A.1‖
    have hsmul : r • A.1 = (r : 𝕜) • A.1 := by
      ext i j
      simp [RCLike.real_smul_eq_coe_mul]
    rw [hsmul, norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]
/-- Isometry identifying the Hermitian subtype with the real submodule. -/
def toHermitianSubmodule : HermitianMat 𝕜 n ≃ᵢ hermitianSubmodule 𝕜 n where
  toFun A := ⟨A.1, A.2⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := fun _ _ => rfl
/-- Identity on entries into the target space endowed with the given real norm. -/
noncomputable def withHermitianNorm (N : RealNorm (hermitianSubmodule 𝕜 n)) :
    HermitianMat 𝕜 n → WithNorm N :=
  fun A => WithNorm.ofX N (toHermitianSubmodule A)
end StructureCompetition.MatrixPolynomial
namespace StructureCompetition.MatrixPolynomial
open scoped ENNReal Matrix.Norms.L2Operator
/-- A nonempty finite selection not exceeding the prescribed cardinality. -/
abbrev GlobalMenu (ι : Type*) (j : ℕ) := {T : Finset ι // T.Nonempty ∧ T.card ≤ j}
section
variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} {j : ℕ}
/-- Supremum of pointwise menu errors over the whole space, possibly infinite. -/
noncomputable def globalMenuErr (S : ι → Set X) (T : GlobalMenu ι j) : ℝ≥0∞ :=
  ⨆ x : X, ENNReal.ofReal (menuPointErr S T.1 T.2.1 x)
/-- Infimum of global menu errors, with the value infinity if no menu is available. -/
noncomputable def globalW (S : ι → Set X) (j : ℕ) : ℝ≥0∞ :=
  ⨅ T : GlobalMenu ι j, globalMenuErr S T
end
variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
/-- Global error using robust components. -/
noncomputable def globalW_R (f : X → Y) (j : ℕ) : ℝ≥0∞ :=
  globalW (fun c => f '' componentSet f c) j
/-- Global error using stable components. -/
noncomputable def globalW_M (f : X → Y) (j : ℕ) : ℝ≥0∞ :=
  globalW (fun c => f '' stableComponentSet f c) j
universe u
variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
/-- Possible global errors across all continuous surjections from a space in the same universe. -/
def presentationErrors (f : HermitianMat 𝕜 n → HermitianMat 𝕜 n) (j : ℕ)
    (E : ∀ {Q : Type u} [TopologicalSpace Q], (Q → HermitianMat 𝕜 n) → ℕ → ℝ≥0∞) :
    Set ℝ≥0∞ :=
  {e | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → HermitianMat 𝕜 n),
    Continuous q ∧ Function.Surjective q ∧ E (f ∘ q) j = e}
/-- The identity presentation attains the minimum full-space cost under both component policies. -/
theorem global_presentation_isLeast (P : OddPosLeadPoly) (j : ℕ) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    IsLeast (presentationErrors f j globalW_R) (globalW_R f j) ∧
    IsLeast (presentationErrors f j globalW_M) (globalW_R f j) := by sorry
end StructureCompetition.MatrixPolynomial
namespace StructureCompetition.ChapterEight
open Set Filter Topology MatrixPolynomial
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
/-- On a ball realizing the full scalar cover number, every smaller menu has strictly positive error under either presented policy. -/
theorem flagship_actual_semialgebraic (P : OddPosLeadPoly)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {r : ℝ} (hr : 0 < r) (ht : tauBall P r 0 le_rfl = P.tau) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 r
    W_inf_R (f ∘ q) K = 0 ∧ W_inf_M (f ∘ q) K = 0 ∧
    ∀ j, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n →
      0 < W_R (f ∘ q) K j ∧ 0 < W_M (f ∘ q) K j := by sorry
/-- The obstruction persists when the same test ball is transported to an arbitrary real norm on the target. -/
theorem flagship_actual_any_norm (N : RealNorm (hermitianSubmodule 𝕜 n)) (P : OddPosLeadPoly)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {r : ℝ} (hr : 0 < r) (ht : tauBall P r 0 le_rfl = P.tau) :
    let F := withHermitianNorm N ∘ matPoly (𝕜 := 𝕜) (n := n) P
    let K := withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) r
    W_inf_R (F ∘ q) K = 0 ∧ W_inf_M (F ∘ q) K = 0 ∧
    ∀ j, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n →
      0 < W_R (F ∘ q) K j ∧ 0 < W_M (F ∘ q) K j := by sorry
end StructureCompetition.ChapterEight
/-! ## Spacing and the oscillating example -/
namespace StructureCompetition.Spacing
open Filter Topology Set MeasureTheory
/-- Flags for the left and right boundary intervals. -/
abbrev Role := Bool × Bool
/-- Test whether the current edge is the first or last edge. -/
def role (r i : ℕ) : Role := (decide (i = 0), decide (i = r))
/-- Ordered menu with walls at zero and one. Only a boundary edge may have length zero. -/
structure Menu where
  r : ℕ
  node : ℕ → ℝ
  left : node 0 = 0
  right : node (r+1) = 1
  ordered : ∀ i, i ≤ r → node i ≤ node (i+1)
  strict : ∀ i, 0 < i → i < r → node i < node (i+1)
namespace Menu
variable (m : Menu)
/-- Count menu nodes at or below x, excluding the extra walls. -/
noncomputable def countLE (x : ℝ) : ℕ :=
  (Finset.range m.r |>.filter fun i => m.node (i+1) ≤ x).card
/-- Empirical cumulative distribution normalized by the actual menu size. -/
noncomputable def empirical (x : ℝ) := (m.countLE x : ℝ) / m.r
end Menu
/-- At each stage choose a grid menu between two cardinality limits and pay a role-dependent local edge cost. -/
structure Problem where
  k : ℕ → ℕ
  grid : ℕ → Finset ℝ
  cost : ℕ → Role → ℝ → ℝ → ℝ
  minCount : ℕ → ℕ := fun _ => 1
namespace Problem
variable (P : Problem) (N : ℕ) (m : Menu)
/-- The size is admissible and all nodes and walls are on the grid. -/
def Valid : Prop :=
  P.minCount N ≤ m.r ∧ m.r ≤ P.k N ∧ ∀ i ≤ m.r+1, m.node i ∈ P.grid N
/-- Cost of one edge, including its boundary flags. -/
noncomputable def edgeCost (i : ℕ) : ℝ :=
  P.cost N (role m.r i) (m.node i) (m.node (i+1))
/-- The largest cost among all edges. -/
noncomputable def value : ℝ :=
  (Finset.range (m.r+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m.r)⟩ (P.edgeCost N m)
/-- An edge that occurs in some admissible menu. -/
def Edge (s : Role) (x y : ℝ) : Prop :=
  ∃ M : Menu, P.Valid N M ∧ ∃ i ≤ M.r,
    role M.r i = s ∧ M.node i = x ∧ M.node (i+1) = y
/-- All attainable objective values at this stage. -/
def values : Set ℝ := {v | ∃ M, P.Valid N M ∧ P.value N M = v}
/-- Infimum of attainable values. -/
noncomputable def optimum : ℝ := sInf (P.values N)
end Problem
/-- The budget diverges, the walls are available and the mesh is little-oh of the reciprocal budget. -/
structure Fine (P : Problem) : Prop where
  grow : Tendsto P.k atTop atTop
  budget : ∀ᶠ N in atTop, P.minCount N ≤ P.k N
  walls : ∀ᶠ N in atTop, 0 ∈ P.grid N ∧ 1 ∈ P.grid N
  mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x ∈ Icc (0:ℝ) 1,
    ∃ y ∈ P.grid N, y ∈ Icc (0:ℝ) 1 ∧ (P.k N : ℝ) * |y-x| ≤ ε
/-- A bounded objective uniformly bounds every gap after multiplication by the budget. -/
def Confined (P : Problem) : Prop :=
  ∀ c : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ m : Menu, P.Valid N m →
    P.value N m ≤ c → ∀ i ≤ m.r, (P.k N : ℝ) * (m.node (i+1) - m.node i) ≤ B
/-- On bounded scaled gaps, the profile gives a necessary and sufficient cost threshold up to arbitrarily small slack. -/
def ThresholdLaw (P : Problem) (c : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    ∀ s x y, P.Edge N s x y → x < y → (P.k N : ℝ) * (y-x) ≤ B →
    ∀ z ∈ Icc x y,
      (P.cost N s x y ≤ c → (P.k N : ℝ) * (y-x) ≤ G z + ε) ∧
      ((P.k N : ℝ) * (y-x) ≤ G z - ε → P.cost N s x y ≤ c)
/-- Integral of the reciprocal gap profile from zero to x. -/
noncomputable def cumulative (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (g t)⁻¹
/-- Reciprocal profile integral on the unit interval. -/
noncomputable def total (g : ℝ → ℝ) : ℝ := cumulative g 1
/-- Cumulative integral extended by constants off the unit interval. -/
noncomputable def distribution (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  cumulative g (min 1 (max 0 x))
/-- Positive continuous profiles increasing weakly in the cost level, whose total decreases strictly through one. -/
structure Family (c₀ : ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ c > c₀, ∀ x ∈ Icc (0:ℝ) 1, 0 < G c x
  cont : ContinuousOn (Function.uncurry G) (Ioi c₀ ×ˢ Icc 0 1)
  mono : ∀ x ∈ Icc (0:ℝ) 1, MonotoneOn (fun c => G c x) (Ioi c₀)
  anti : StrictAntiOn (fun c => total (G c)) (Ioi c₀)
  above : ∃ c > c₀, 1 < total (G c)
  below : ∃ c > c₀, total (G c) < 1
/-- The grid, confinement, profile and edge-threshold hypotheses taken together. -/
structure Assumptions (P : Problem) (c₀ : ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  fine : Fine P
  confined : Confined P
  family : Family c₀ G
  law : ∀ c > c₀, ThresholdLaw P c (G c)
/-- An admissible cost for which the total reciprocal profile integral equals one. -/
def IsLevel (c₀ : ℝ) (G : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  c₀ < c ∧ total (G c) = 1
/-- Convergence of the cost on every subsequence of positive edges of fixed role with convergent positions and scaled lengths. -/
def SequentialLaw (P : Problem) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ (s : Role) (φ : ℕ → ℕ), StrictMono φ → ∀ x y : ℕ → ℝ,
    (∀ i, P.Edge (φ i) s (x i) (y i) ∧ x i < y i) →
      ∀ u v : ℝ, Tendsto x atTop (𝓝 u) →
        Tendsto (fun i => (P.k (φ i) : ℝ) * (y i - x i)) atTop (𝓝 v) →
        Tendsto (fun i => P.cost (φ i) s (x i) (y i)) atTop (𝓝 (L v u))
/-- Some bounded-cost sequence exists, and each bounded-cost sequence has bounded scaled gaps. -/
def BoundedMenus (P : Problem) : Prop :=
  (∃ M : ℕ → Menu, ∃ C : ℝ, ∀ᶠ N in atTop, P.Valid N (M N) ∧ P.value N (M N) ≤ C) ∧
  ∀ M : ℕ → Menu, (∃ C : ℝ, ∀ᶠ N in atTop, P.Valid N (M N) ∧ P.value N (M N) ≤ C) →
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ i ≤ (M N).r,
      (P.k N:ℝ) * ((M N).node (i+1) - (M N).node i) ≤ B
/-- Uniform grid of reciprocal integer mesh including both walls for positive denominator. -/
noncomputable def integerGrid (d : ℕ) : Finset ℝ :=
  (Finset.range (d+1)).image (fun i : ℕ => (i : ℝ) / d)
variable {P : Problem} {c₀ : ℝ} {G : ℝ → ℝ → ℝ} {L : ℝ → ℝ → ℝ}
/-- The unique level is the limiting optimum. Every asymptotically optimal sequence uses asymptotically full budget and has the same limiting distribution. -/
theorem spacing (h : Assumptions P c₀ G) :
    ∃ c : ℝ, IsLevel c₀ G c ∧ (∀ d, IsLevel c₀ G d → d = c) ∧
      (∃ A : ℕ → Menu, ∀ᶠ N in atTop, P.Valid N (A N) ∧ P.value N (A N) = P.optimum N) ∧
      Tendsto P.optimum atTop (𝓝 c) ∧
      ∀ M : ℕ → Menu, (∀ᶠ N in atTop, P.Valid N (M N)) →
        Tendsto (fun N => P.value N (M N)) atTop (𝓝 c) →
          Tendsto (fun N => ((M N).r:ℝ) / P.k N) atTop (𝓝 1) ∧
          TendstoUniformly (fun N => (M N).empirical) (distribution (G c)) atTop := by sorry
/-- The sequential limit and the two scalar comparisons imply the threshold assumptions. -/
theorem Assumptions.of_sequential {c₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (hf : Fine P) (hc : Confined P) (hg : Family c₀ G) (hl : SequentialLaw P L)
    (ht : ∀ c > c₀, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ≥ 0,
      (L v u ≤ c ↔ v ≤ G c u) ∧ (L v u < c ↔ v < G c u)) :
    Assumptions P c₀ G := by sorry
namespace Oscillation
/-- A cost floor alternating between zero and one. -/
noncomputable def floorCost (N : ℕ) : ℝ := if Even N then 0 else 1
/-- Integer grids with quadratic denominator and a parity-dependent floor on edge costs. -/
noncomputable def exampleProblem : Problem where
  k := id
  grid := fun N => integerGrid (N^2)
  cost := fun N _ x y => max (2*(N:ℝ)*(y-x)) (floorCost N)
/-- The constant-in-position threshold profile c divided by two. -/
noncomputable def half (c _ : ℝ) : ℝ := c / 2
/-- Nodes of the optimal menu with one unusually short initial edge. -/
noncomputable def points (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (N:ℝ)^2
  | j+2 => ((j:ℝ)+1) / (N:ℝ)
variable {N : ℕ}
lemma points_last (hN : 2 ≤ N) : points N (N+1) = 1 := by
  cases N with
  | zero => exact (Nat.not_succ_le_zero _ hN).elim
  | succ N =>
    rw [points, Nat.cast_succ, div_self (by positivity)]
lemma points_step (hN : 2 ≤ N) (i : ℕ) :
    points N i < points N (i+1) ∧
      (N:ℝ)*(points N (i+1) - points N i) ≤ 1 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  obtain _|_|j := i
  · simp only [points, sub_zero]
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  · simp only [points, Nat.cast_zero, zero_add]
    constructor
    · exact one_div_lt_one_div_of_lt hp (by nlinarith)
    · have he : (N:ℝ) * (1 / (N:ℝ) - 1 / (N:ℝ)^2) = 1 - 1/(N:ℝ) := by
        field_simp
      rw [he]
      exact sub_le_self _ (by positivity)
  · rw [points, points, Nat.cast_succ]
    refine ⟨(div_lt_div_iff_of_pos_right hp).mpr (by linarith), ?_⟩
    rw [← sub_div, mul_div_cancel₀ _ hp.ne']
    linarith
/-- The specific ordered menu attaining optimum two for N at least two. -/
noncomputable def witness (N : ℕ) (hN : 2 ≤ N) : Menu where
  r := N
  node := points N
  left := rfl
  right := points_last hN
  ordered := fun i _ => (points_step hN i).1.le
  strict := fun i _ _ => (points_step hN i).1
/-- The threshold assumptions hold but no sequential law exists, even with an explicit sequence of exact minimizers. -/
theorem threshold_not_sequential :
    BoundedMenus exampleProblem ∧ Assumptions exampleProblem 1 half ∧
    (∀ N (hN : 2 ≤ N), exampleProblem.Valid N (witness N hN) ∧
      exampleProblem.value N (witness N hN) = exampleProblem.optimum N ∧
      exampleProblem.optimum N = 2) ∧
    ¬ ∃ L : ℝ → ℝ → ℝ, SequentialLaw exampleProblem L := by sorry
end Oscillation
end StructureCompetition.Spacing
/-! ## Scalar tests for the cubic and its critical scaling -/
namespace StructureCompetition.CubicMenus
open MatrixPolynomial
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
/-- The cut has enough slots for all positive and negative outliers. -/
def CutFits (n i j : ℕ) (p : Fin (n+1)) : Prop :=
  i ≤ p.val ∧ j ≤ n - p.val
/-- Number of cuts in the sharp threshold when at most N entries are outliers. -/
def cutCount (n N : ℕ) : ℕ := N / (n-N+1) + 1
/-- Greatest possible number of strict outliers in the unit Schatten ball for positive threshold and exponent. -/
noncomputable def outlierCap (n : ℕ) (b t : ℝ) : ℕ := min n (⌈b ^ (-t)⌉₊ - 1)
/-- Positions strictly above the positive fold height. -/
noncomputable def hiSlots (b : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := {i | b < x i}
/-- Positions strictly below the opposite fold height. -/
noncomputable def loSlots (b : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := {i | x i < -b}
/-- The Hermitian targets compatible with the given spectral cut. -/
def cut (b : ℝ) (p : Fin (n+1)) : Set (HermitianMat 𝕜 n) :=
  {Y | CutFits n (hiSlots b Y.sortedEig).card (loSlots b Y.sortedEig).card p}
/-- Mass required by a flat block with u excess positions and specified error. -/
noncomputable def signCost (b t w : ℝ) (p u : ℕ) : ℝ :=
  ((p+u:ℕ):ℝ) * (b + w*(u:ℝ)^(-(1/t)))^t
/-- One sign fits the unit mass budget beyond an outer cut. -/
def EndTest (n : ℕ) (b t w : ℝ) (p : ℕ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ u ≤ n-p ∧ signCost b t w p u ≤ 1
/-- Two signs share one unit mass budget across a gap. -/
def GapTest (n : ℕ) (b t w : ℝ) (p q : ℕ) : Prop :=
  ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u+v ≤ q-p ∧
    signCost b t w p u + signCost b t w (n-q) v ≤ 1
/-- Consecutive selected cuts with no selected cut strictly between them. -/
def Adjacent (T : Finset (Fin (n+1))) (p q : Fin (n+1)) : Prop :=
  p ∈ T ∧ q ∈ T ∧ p < q ∧ ∀ r ∈ T, r ≤ p ∨ q ≤ r
/-- An outer cut or one interior gap admits an adversarial spectral block. -/
def MenuTest (b t w : ℝ) (T : Finset (Fin (n+1))) : Prop :=
  (∃ p, IsGreatest (T : Set (Fin (n+1))) p ∧ EndTest n b t w p.val) ∨
  (∃ q, IsLeast (T : Set (Fin (n+1))) q ∧ EndTest n b t w (n-q.val)) ∨
  (∃ p q, Adjacent T p q ∧ GapTest n b t w p.val q.val)
/-- Zero and the positive errors witnessed by the scalar test. -/
def successfulErrors (b t : ℝ) (T : Finset (Fin (n+1))) : Set ℝ :=
  {w | w = 0 ∨ 0 < w ∧ MenuTest b t w T}
/-- Supremum of the witnessed errors for a menu of cuts. -/
noncomputable def menuValue (b t : ℝ) (T : Finset (Fin (n+1))) : ℝ :=
  sSup (successfulErrors b t T)
/-- All cuts up to and including the selected end. -/
def isolatedEndMenu (p : Fin (n+1)) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => i ≤ p)
/-- All cuts outside one open gap. -/
def isolatedGapMenu (p q : Fin (n+1)) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => i ≤ p ∨ q ≤ i)
/-- Value of the menu isolating one outer interval. -/
noncomputable def endValue (b t : ℝ) (p : Fin (n+1)) := menuValue b t (isolatedEndMenu p)
/-- Value of the menu isolating one interior gap. -/
noncomputable def gapValue (b t : ℝ) (p q : Fin (n+1)) := menuValue b t (isolatedGapMenu p q)
end StructureCompetition.CubicMenus
namespace StructureCompetition.CubicTransition
open Set Filter Topology Spacing CubicMenus
variable {n : ℕ}
/-- Recover a cut index from its normalized position, capped by n. -/
noncomputable def index (n : ℕ) (x : ℝ) : Fin (n+1) :=
  ⟨min ⌊x*n⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩
/-- Reflect a cut across the center. -/
def mirror (p : Fin (n+1)) : Fin (n+1) :=
  ⟨n-p.val,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
/-- Charge a boundary edge or an interior gap using the respective scalar test. -/
noncomputable def edgeValue (b t : ℝ) (s : Role) (p q : Fin (n+1)) : ℝ :=
  if s.1 then endValue b t (mirror q)
  else if s.2 then endValue b t p else gapValue b t p q
/-- The scaled bottleneck problem on the normalized grid of cuts. -/
noncomputable def edgeProblem (d k : ℕ → ℕ) (height scale : ℕ → ℝ) (t : ℝ) : Problem where
  k := k
  grid N := integerGrid (d N)
  cost N s x y := scale N * edgeValue (height N) t s (index (d N) x) (index (d N) y) ^ t
/-- Fold height at the critical scale with perturbation α divided by the budget. -/
noncomputable def criticalHeight (t α : ℝ) (n k : ℕ) : ℝ :=
  (n:ℝ)^(-(1/t)) * (1 + α/(k:ℝ))
/-- Critical edge problem with objective multiplied by the budget to the power t plus one. -/
noncomputable def criticalProblem (d k : ℕ → ℕ) (t α : ℝ) : Problem :=
  edgeProblem d k (fun N => criticalHeight t α (d N) (k N))
    (fun N => (k N:ℝ)^(t+1)) t
/-- Critical fractional exponent t divided by t plus one. -/
noncomputable def criticalR (t : ℝ) : ℝ := t / (t+1)
/-- Symmetric sum of the two fractional powers. -/
noncomputable def criticalM (t x : ℝ) : ℝ :=
  x ^ criticalR t + (1-x) ^ criticalR t
/-- Piecewise limiting cost numerator. -/
noncomputable def costBranch (t α v : ℝ) : ℝ :=
  if -α ≤ v then (max (v-t*α) 0 / (t+1)) ^ (t+1) else v * (-α) ^ t
/-- The limiting cost at a given scaled gap length and position. -/
noncomputable def criticalL (t α v x : ℝ) : ℝ :=
  costBranch t α v / criticalM t x ^ (t+1)
variable {d k : ℕ → ℕ} {t : ℝ}
/-- The indicated piecewise profile gives the sequential limit when the budget diverges sublinearly in dimension. -/
theorem critical_sequential_law (ht : 1 ≤ t) (α : ℝ)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    SequentialLaw (criticalProblem d k t α) (criticalL t α) := by sorry
end StructureCompetition.CubicTransition
/-! ## Explicit matrix formulas for raw coordinates and the Schatten target -/
namespace StructureCompetition.BookEight
open MatrixPolynomial
open scoped Matrix Matrix.Norms.Elementwise
section
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
/-- The direct weighted sum of Hermitian outer products in raw coordinates. -/
def sumRaw (P : RankOneAtom.Raw 𝕜 n m) : HermMat 𝕜 n :=
  ∑ i, (P i).1 • HermMat.rankOne (P i).2
/-- All closed outputs of actual raw components, without imposing sign labels. -/
def rawClosed (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ)
    (c : ConnectedComponents (robustLocus (sumRaw (𝕜 := 𝕜) (n := n) (m := m)))) :=
  closure (sumRaw '' componentSet sumRaw c)
/-- At least as many raw columns as the dimension suffice for zero error, even with a single component and an arbitrary norm. -/
theorem raw_all_menus (hn : 1 ≤ n) (hm : n ≤ m) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (rawClosed 𝕜 n m) = 0 ∧
      ∀ j ≥ 1, WithNorm.W_norm N (rawClosed 𝕜 n m) j = 0 := by sorry
end
/-- The Schatten t norm, given by the t-sum of absolute eigenvalues. -/
def spectralSize {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (t : ℝ) (Y : HermMat 𝕜 n) : ℝ :=
  (∑ i, |HermMat.eigDesc Y i| ^ t) ^ (1/t)
/-- The displayed formula is subadditive, absolutely homogeneous and definite. -/
theorem spectralSize_laws (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    (∀ X Y : HermMat 𝕜 n, spectralSize t (X+Y) ≤ spectralSize t X + spectralSize t Y) ∧
    (∀ (r : ℝ) (X : HermMat 𝕜 n), spectralSize t (r • X) = |r| * spectralSize t X) ∧
    (∀ X : HermMat 𝕜 n, spectralSize t X = 0 → X = 0) := by sorry
/-- Package this explicit eigenvalue formula with its norm laws. -/
def spectralMetric (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) (ht : 1 ≤ t) : RealNorm (HermMat 𝕜 n) where
  toFun := spectralSize t
  map_add_le' := (spectralSize_laws 𝕜 n t ht).1
  map_smul' := (spectralSize_laws 𝕜 n t ht).2.1
  eq_zero_of_map_eq_zero' := (spectralSize_laws 𝕜 n t ht).2.2
section
open RankOneAtom
variable {n m : ℕ}
/-- For the effective components, both the adaptive error and one-component error have exact formulas. -/
theorem component_schatten (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n)
    (t : ℝ) (ht : 1 ≤ t) :
    (WithNorm.W_inf_norm (spectralMetric 𝕜 n t ht) (outputs 𝕜 n m)) ^ t =
      1 - (m : ℝ) / (n : ℝ) ∧
    (WithNorm.W_norm (spectralMetric 𝕜 n t ht) (outputs 𝕜 n m) 1) ^ t =
      1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := by sorry
end
end StructureCompetition.BookEight
namespace StructureCompetition.BookEight
open MatrixPolynomial CubicMenus
open scoped Matrix Matrix.Norms.L2Operator
open Polynomial
universe u
lemma cubic_natDegree (a : ℝ) :
    (X ^ 3 - C (3 * a ^ 2) * X : ℝ[X]).natDegree = 3 := by
  have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (C (3 * a ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by
    calc (C (3 * a ^ 2) * X : ℝ[X]).natDegree
        ≤ (C (3 * a ^ 2) : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (show _ < _ from h2.trans_lt ((show (1:ℕ) < 3 from Nat.lt_succ_of_le (Nat.le_succ 1)).trans_eq h1.symm)), h1]
/-- The scalar cubic evaluated in the matrix functional calculus. -/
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
      Polynomial.degree_lt_degree (show _ < _ from h2.trans_lt ((show (1:ℕ) < 3 from Nat.lt_succ_of_le (Nat.le_succ 1)).trans_eq h1.symm))
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt]
    simp
/-- Hermitian matrices with the specified Schatten metric. -/
abbrev SchattenTarget (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :=
  WithNorm (spectralMetric 𝕜 n t ht)
variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ} {a t α : ℝ}
set_option linter.auxLemma false
theorem embedTarget._proof_1 (A : HermitianMat 𝕜 n) : A.1.IsHermitian := A.2
/-- Change only the target metric, keeping every entry unchanged. -/
def embedTarget (ht : 1 ≤ t) (A : HermitianMat 𝕜 n) : SchattenTarget 𝕜 n ht :=
  WithNorm.ofX (spectralMetric 𝕜 n t ht) ⟨A.val,embedTarget._proof_1 A⟩
/-- The cut subset in the chosen metric. -/
def sampleCut (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1)) : Set (SchattenTarget 𝕜 n ht) :=
  embedTarget ht '' cut b p
/-- The cubic matrix map followed by the entrywise identity on its target. -/
def sampleCubic (ht : 1 ≤ t) (a : ℝ) : HermitianMat 𝕜 n → SchattenTarget 𝕜 n ht :=
  embedTarget ht ∘ matPoly (cubicPoly a)
/-- For compact targets between the unit sphere and ball, both policies have the same exact zero-error threshold. -/
theorem cubic_threshold (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1)
    {j : ℕ} (hj : 1 ≤ j) :
    let k := cutCount n (outlierCap n (2*a^3) t)
    W_inf_R (sampleCubic ht a) K = 0 ∧ W_inf_M (sampleCubic ht a) K = 0 ∧
    W_R (sampleCubic ht a) K j = W_M (sampleCubic ht a) K j ∧
    (W_R (sampleCubic ht a) K j = 0 ↔ k ≤ j) ∧ (0 < W_R (sampleCubic ht a) K j ↔ j < k) := by sorry
/-- Arbitrary semialgebraic presentations retain zero adaptive error and the lower bounds from the spectral cuts. -/
theorem cubic_actual_presentation (ht : 1 ≤ t) (ha : 0 < a)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_inf_R (sampleCubic ht a ∘ q) K = 0 ∧ W_inf_M (sampleCubic ht a ∘ q) K = 0 ∧
    W (sampleCut ht (2*a^3)) K j ≤ W_R (sampleCubic ht a ∘ q) K j ∧
    W (sampleCut ht (2*a^3)) K j ≤ W_M (sampleCubic ht a ∘ q) K j := by sorry
/-- Strict one-policy advantage in every semialgebraic presentation is equivalent to the strict outlier inequality. -/
theorem cubic_all_actual_iff {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} {t a : ℝ}
    (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n),
      SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q →
      W_inf_R (sampleCubic ht a ∘ q) K < W_R (sampleCubic ht a ∘ q) K 1 ∧
      W_inf_M (sampleCubic ht a ∘ q) K < W_M (sampleCubic ht a ∘ q) K 1) ↔
      n < 2 * outlierCap n (2*a^3) t := by sorry
/-- At or above the stated critical parameter both component rules have zero error at budget k. -/
theorem critical_zero (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (hα : 1/t ≤ α) (he : 2*a^3 = CubicTransition.criticalHeight t α n k)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    W_R (sampleCubic ht a) K k = 0 ∧ W_M (sampleCubic ht a) K k = 0 := by sorry
end StructureCompetition.BookEight
end
