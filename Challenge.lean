module
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Tactic
@[expose] public section
set_option maxHeartbeats 4000000
namespace MAIS.Decay end MAIS.Decay namespace MAIS.O5AnalyticSlope end MAIS.O5AnalyticSlope namespace MAIS.O5Exponential end MAIS.O5Exponential namespace MAIS.O5ExponentialAngular end MAIS.O5ExponentialAngular namespace MAIS.O5Regular end MAIS.O5Regular namespace MAIS.O5ReluSelection end MAIS.O5ReluSelection namespace MAIS.O5ResonantData end MAIS.O5ResonantData namespace MAIS.O5ResonantMultiFace end MAIS.O5ResonantMultiFace namespace MAIS.O5ResonantTaylor end MAIS.O5ResonantTaylor namespace MAIS.O5SlopeCoordinates end MAIS.O5SlopeCoordinates namespace MAIS.O5SlopeUniform end MAIS.O5SlopeUniform namespace MAIS.O5WeightedAngularLimit end MAIS.O5WeightedAngularLimit namespace MAIS.SelectionAllOff end MAIS.SelectionAllOff namespace MAIS.SelectionAngularVelocity end MAIS.SelectionAngularVelocity namespace MAIS.SelectionEnergy end MAIS.SelectionEnergy namespace MAIS.SelectionExponentialEnvelope end MAIS.SelectionExponentialEnvelope namespace MAIS.SelectionFace end MAIS.SelectionFace namespace MAIS.SelectionFaceOperator end MAIS.SelectionFaceOperator namespace MAIS.SelectionFaceProjection end MAIS.SelectionFaceProjection namespace MAIS.SelectionFaceTaylor end MAIS.SelectionFaceTaylor namespace MAIS.SelectionGaussianSupport end MAIS.SelectionGaussianSupport namespace MAIS.SelectionLaw end MAIS.SelectionLaw namespace MAIS.SelectionNonDirac end MAIS.SelectionNonDirac namespace MAIS.SelectionNonzeroLimit end MAIS.SelectionNonzeroLimit namespace MAIS.SelectionNormalizedFlow end MAIS.SelectionNormalizedFlow namespace MAIS.SelectionPositiveBarrier end MAIS.SelectionPositiveBarrier namespace MAIS.SelectionRadial end MAIS.SelectionRadial namespace MAIS.SelectionRadialFlow end MAIS.SelectionRadialFlow namespace MAIS.SelectionRelativeFlow end MAIS.SelectionRelativeFlow namespace MAIS.SelectionScaleGap end MAIS.SelectionScaleGap namespace MAIS.SelectionSupport end MAIS.SelectionSupport namespace MAIS.SelectionTaylorRemainder end MAIS.SelectionTaylorRemainder namespace MAIS.SelectionUniformFace end MAIS.SelectionUniformFace namespace MAIS.SelectionVariance end MAIS.SelectionVariance section
open scoped Pointwise namespace MAIS.Decay
section HalfSets
variable {G : Type*} [Group G]
variable [Finite G]
end HalfSets
open scoped BigOperators
section Correlation
variable {G : Type*} [Group G] [Fintype G]
noncomputable section
def mean (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G
def center (f : G → ℝ) (x : G) : ℝ := f x - mean f
def sqNorm (f : G → ℝ) : ℝ := ∑ x, (f x) ^ 2
def parameterSqNorm (u v w : G → ℝ) : ℝ := sqNorm u + sqNorm v + sqNorm w
def correlation (u v w : G → ℝ) : ℝ :=
  (∑ a, ∑ b, center w (a * b) * max 0 (u a + v b)) / (Fintype.card G : ℝ) ^ 2
variable {ι : Type*} [Fintype ι]
def networkCorrelation (u v w : ι → G → ℝ) : ℝ := ∑ i, correlation (u i) (v i) (w i)
def networkSqNorm (u v w : ι → G → ℝ) : ℝ := ∑ i, parameterSqNorm (u i) (v i) (w i)
/-- Summed ReLU logits for the group multiplication task. -/
def networkLogits (u v w : ι → G → ℝ) (a b c : G) : ℝ :=
  ∑ i, w i c * max 0 (u i a + v i b)
end end Correlation end MAIS.Decay end section
open scoped BigOperators Topology
open Filter namespace MAIS.Decay
variable {G : Type*} [Group G] [Fintype G]
variable {ι : Type*} [Fintype ι]
noncomputable section
/-- One example's cross-entropy for logits indexed by group elements. -/
def crossEntropy (z : G → ℝ) (label : G) : ℝ :=
  Real.log (∑ c, Real.exp (z c)) - z label
/-- Arithmetic mean over the full group input table. -/
def tableMean (f : G → G → ℝ) : ℝ :=
  (∑ a, ∑ b, f a b) / (Fintype.card G : ℝ) ^ 2
/-- Cross-entropy on the group multiplication task with the uniform full table. -/
def networkCrossEntropy (u v w : ι → G → ℝ) : ℝ :=
  tableMean fun a b => crossEntropy (networkLogits u v w a b) (a * b)
/-- The full A5 objective with ordinary squared Euclidean weight decay. -/
def decayObjective (rate : ℝ) (u v w : ι → G → ℝ) : ℝ :=
  networkCrossEntropy u v w + rate * networkSqNorm u v w
end end MAIS.Decay end section
open ComplexConjugate Finset
open scoped BigOperators namespace MAIS.SelectionSupport noncomputable section
/-- The O5 weight of a conjugation class from pairings with characters of unit norm
in the uniform inner product. `scale` is the norm of the centered logit tensor. -/
def classWeight {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (classOf : ι → κ) (pairing : ι → ℂ) (scale : ℝ) (k : κ) : ℝ :=
  Real.sqrt (∑ i ∈ univ.filter (fun i => classOf i = k), (‖pairing i‖ / scale) ^ 2)
section Group
variable {G : Type*} [Group G] [Fintype G]
def characterPairing (logits : G → G → G → ℝ) (character : G → ℂ) : ℂ :=
  (∑ a, ∑ b, ∑ c, (logits a b c : ℂ) * conj (character (a * b * c⁻¹))) /
    (Fintype.card G : ℂ) ^ 3
variable [DecidableEq G]
end Group end end MAIS.SelectionSupport end section
open Filter MeasureTheory Set
open scoped ENNReal Topology namespace MAIS.SelectionLaw
variable {Ω ι T : Type*} [MeasurableSpace Ω]
def keySet (ε : ℝ) (weight : Ω → ι → ℝ) (x : Ω) : Set ι :=
  {i | ε ≤ weight x i}
noncomputable def law (μ : Measure Ω) (ε : ℝ) (weight : Ω → ι → ℝ) : Measure (Set ι) :=
  μ.map (keySet ε weight)
end MAIS.SelectionLaw end section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology namespace MAIS.SelectionGaussianSupport
section FullSupport
variable {I : Type*} [Fintype I]
end FullSupport
section Gaussian
open ProbabilityTheory
variable {I : Type*} [Fintype I]
/-- Independent real normal coordinates with mean zero and standard deviation `τ`. -/
noncomputable def iidGaussian (I : Type*) [Fintype I] (τ : ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => gaussianReal 0 (τ ^ 2))
end Gaussian
section LimitingLaw
open MAIS.SelectionLaw
variable {Ω ι T : Type*} [MeasurableSpace Ω] [Finite ι] {l : Filter T} [l.NeBot]
  [l.IsCountablyGenerated]
end LimitingLaw end MAIS.SelectionGaussianSupport end section
open scoped BigOperators Topology
open Filter Set MAIS.Decay namespace MAIS.SelectionRadial noncomputable section
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]
abbrev Params (I G : Type*) := (I → G → ℝ) × (I → G → ℝ) × (I → G → ℝ)
def normSq (p : Params I G) : ℝ := networkSqNorm p.1 p.2.1 p.2.2
def rawLogits (p : Params I G) : G → G → G → ℝ := networkLogits p.1 p.2.1 p.2.2
def objective (rate : ℝ) (p : Params I G) : ℝ :=
  decayObjective rate p.1 p.2.1 p.2.2
/-- Sequential limits of derivatives of the actual, unfrozen objective. -/
def reachable (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  { L | ∃ (x : ℕ → Params I G) (D : ℕ → Params I G →L[ℝ] ℝ),
      Tendsto x atTop (𝓝 p) ∧ Tendsto D atTop (𝓝 L) ∧
        ∀ n, HasFDerivAt (objective rate) (D n) (x n) }
/-- The finite-dimensional Clarke subdifferential expressed in covectors. -/
def clarke (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  closure (convexHull ℝ (reachable rate p))
end end MAIS.SelectionRadial end section
open Filter MeasureTheory Set
open scoped BigOperators Interval NNReal Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionRelativeFlow namespace MAIS.SelectionEnergy noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
def coordinate (i : I) (a : G) : (I → G → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => G → ℝ) i)
def firstWeight (i : I) (a : G) : Params I G →L[ℝ] ℝ :=
  (coordinate i a).comp (ContinuousLinearMap.fst ℝ _ _)
def secondWeight (i : I) (a : G) : Params I G →L[ℝ] ℝ :=
  (coordinate i a).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def outputWeight (i : I) (a : G) : Params I G →L[ℝ] ℝ :=
  (coordinate i a).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
theorem realContinuousAddPalomar : ContinuousAdd ℝ :=
  (IsTopologicalRing.toIsSemitopologicalRing ℝ).toContinuousAdd

/-- Identification of a parameter vector with its covector for the Euclidean
inner product over all input and output weights. -/
def euclideanCovector (v : Params I G) : Params I G →L[ℝ] ℝ :=
  letI : ContinuousAdd ℝ := realContinuousAddPalomar
  ∑ i, ((∑ a, v.1 i a • firstWeight i a) + (∑ a, v.2.1 i a • secondWeight i a) +
    ∑ a, v.2.2 i a • outputWeight i a)
end end MAIS.SelectionEnergy end section
open scoped BigOperators Topology Interval NNReal
open Filter MeasureTheory Set MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionVariance MAIS.SelectionRadialFlow namespace MAIS.SelectionNormalizedFlow noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
omit [Group G] in
def radius (p : Params I G) : ℝ := Real.sqrt (normSq p)
omit [Group G] in
def direction (p : Params I G) : Params I G := (radius p)⁻¹ • p
/-- The normalized loss quotient along a trajectory is measured from the
energy at the zero parameter, with the decay term included. -/
def energyGap (rate : ℝ) (p : Params I G) : ℝ :=
  (objective rate p - objective rate (0 : Params I G)) / normSq p
end end MAIS.SelectionNormalizedFlow end section
open Filter
open scoped BigOperators Topology namespace MAIS.SelectionNonzeroLimit noncomputable section
open MAIS.Decay (center mean networkLogits)
open SelectionRadial (Params rawLogits clarke)
open SelectionSupport (classWeight characterPairing)
variable {G I : Type*} [Group G] [Fintype G] [Fintype I]
abbrev LogitTable (G : Type*) := G → G → G → ℝ
omit [Group G] in
def centeredLogits (p : Params I G) : LogitTable G := fun a b c => center (rawLogits p a b) c
omit [Group G] in
/-- The norm for the uniform inner product on `G³`. -/
def logitNorm (v : LogitTable G) : ℝ :=
  Real.sqrt ((∑ a, ∑ b, ∑ c, (v a b c) ^ 2) / (Fintype.card G : ℝ) ^ 3)
omit [Group G] in
def normalize (v : LogitTable G) : LogitTable G := fun a b c => v a b c / logitNorm v
/-- The normalized grouped weights of the threshold detector. -/
def spectralWeight {J K : Type*} [Fintype J] [DecidableEq K]
    (classOf : J → K) (χ : J → G → ℂ) (v : LogitTable G) (k : K) : ℝ :=
  classWeight classOf (fun j => characterPairing v (χ j)) (logitNorm v) k
end end MAIS.SelectionNonzeroLimit end section
open Set Filter Topology MeasureTheory Real MAIS.Decay
open MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow MAIS.SelectionRadialFlow MAIS.SelectionExponentialEnvelope
open scoped Interval NNReal namespace MAIS.SelectionPositiveBarrier noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
def Traj (rate : ℝ) (p v : ℝ → Params I G) :=
    ContinuousOn p (Ici 0) ∧
    (∀ᵐ t : ℝ, 0 < t → HasDerivAt p (v t) t) ∧
    (∀ᵐ t : ℝ, 0 < t → -euclideanCovector (v t) ∈ clarke rate (p t)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∫ t in a..b, v t) = p b - p a)
end end MAIS.SelectionPositiveBarrier end section
open Set Filter Topology MeasureTheory ProbabilityTheory MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionAllOff MAIS.SelectionLaw MAIS.SelectionNonzeroLimit MAIS.SelectionSupport MAIS.SelectionGaussianSupport
open scoped Interval NNReal ENNReal namespace MAIS.SelectionAllOff noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
abbrev Seed (I G : Type*) := (Fin 3 × I × G) → ℝ
def init (s : Seed I G) : Params I G :=
  (fun i a => s (0,i,a), fun i a => s (1,i,a), fun i a => s (2,i,a))
def law (τ : ℝ≥0) : Measure (Seed I G) := iidGaussian (Fin 3 × I × G) τ
variable {J K : Type*} [Fintype J] [DecidableEq K]
end end MAIS.SelectionAllOff end section
open Set Filter Topology Real MeasureTheory MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow MAIS.SelectionNonzeroLimit MAIS.SelectionSupport MAIS.SelectionPositiveBarrier MAIS.SelectionGaussianSupport MAIS.SelectionAllOff MAIS.SelectionLaw
open scoped NNReal ENNReal namespace MAIS.SelectionNonDirac noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
def κ (G : Type*) [Fintype G] : ℝ :=
    2 * ((Fintype.card G : ℝ)-1) / ((Fintype.card G : ℝ)^3*(2*Fintype.card G+1))
variable [Nonempty I] [Nontrivial G]
variable {J K : Type*} [Fintype J] [DecidableEq K]
end end MAIS.SelectionNonDirac end section
open Real Set Filter Topology MeasureTheory MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow MAIS.SelectionNonDirac MAIS.SelectionAllOff MAIS.SelectionGaussianSupport MAIS.SelectionSupport
open scoped NNReal ENNReal namespace MAIS.SelectionGaussianQuantitative noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
abbrev Coord (I G : Type*) := Fin 3 × I × G
section Norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Norm
variable [Nonempty I] [Nontrivial G] [DecidableEq G]
def r0 (G : Type*) [Fintype G] := sqrt (κ G / 4)
def δ0 (G : Type*) [Fintype G] := κ G / 128
def n (I G : Type*) [Fintype I] [Fintype G] := Fintype.card (Coord I G)
def h0 (I G : Type*) [Fintype I] [Fintype G] := r0 G * δ0 G / sqrt (n I G)
end end MAIS.SelectionGaussianQuantitative end section
open Real Set Filter Topology MeasureTheory MAIS.Decay MAIS.SelectionRadial MAIS.SelectionNonDirac MAIS.SelectionAllOff MAIS.SelectionLaw MAIS.SelectionNonzeroLimit MAIS.SelectionPositiveBarrier
open scoped NNReal ENNReal namespace MAIS.SelectionGaussianQuantitative noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Group G]
  [Nonempty I] [Nontrivial G] [DecidableEq G]
def p1 (I G : Type*) [Fintype I] [Fintype G] (τ : ℝ≥0) :=
  ((((2 : ℕ) : ℝ)*h0 I G)* (sqrt (((2 : ℕ) : ℝ)*π*(τ:ℝ)^2))⁻¹) ^ n I G *
    exp (-(r0 G*(1+δ0 G))^2 / (((2 : ℕ) : ℝ)*(τ:ℝ)^2))
end end MAIS.SelectionGaussianQuantitative end section
open Finset
open scoped BigOperators namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Group G] [Fintype G]
def regular (G : Type) [Group G] [Fintype G] : FDRep ℂ G :=
  FDRep.of (Representation.leftRegular ℂ G)
theorem regular_char [DecidableEq G] (g : G) :
    (regular G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  change LinearMap.trace ℂ (MonoidAlgebra ℂ G) (Representation.leftRegular ℂ G g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  have h (i : G) :
      LinearMap.toMatrix (MonoidAlgebra.basis G ℂ)
        (MonoidAlgebra.basis G ℂ) (Representation.leftRegular ℂ G g) i i =
      if g = 1 then 1 else 0 := by
    rw [LinearMap.toMatrix_apply]
    rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single]
    change (Finsupp.single (g*i) (1:ℂ)) i = _
    rw [Finsupp.single_apply]
    by_cases hg : g = 1
    · simp [hg]
    · have h : g*i ≠ i := fun h => hg (mul_right_cancel (h.trans (one_mul i).symm))
      simp [hg,h]
  unfold Matrix.trace
  simp only [Matrix.diag_apply,h]
  split_ifs <;> simp
end end MAIS.O5Regular end section
open CategoryTheory CategoryTheory.Limits namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Group G] {V W : FDRep ℂ G}
instance catalogHasZeroPalomar : HasZeroObject (FDRep ℂ G) := by
  let Z := FDRep.of (Representation.trivial ℂ G (Fin 0 → ℂ))
  refine ⟨⟨Z,(IsZero.iff_id_eq_zero Z).mpr ?_⟩⟩
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _
theorem underlying_injective (f : V ⟶ W) [Mono f] : Function.Injective f.hom.hom.hom :=
  (Rep.mono_iff_injective ((forget₂ (FDRep ℂ G) (Rep ℂ G)).map f)).mp inferInstance
private theorem underlying_comm (f : V ⟶ W) (g : G) (x : V) :
    f.hom.hom.hom (V.ρ g x) = W.ρ g (f.hom.hom.hom x) :=
  DFunLike.congr_fun (congrArg (fun e => e.hom.hom) (f.comm g)) x
theorem mono_of_eq_dim_isIso (f : V ⟶ W) [Mono f]
    (h : Module.finrank ℂ V = Module.finrank ℂ W) : IsIso f := by
  let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨underlying_injective f,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (underlying_injective f)⟩
  have he (x : V) : e x = f.hom.hom.hom x := rfl
  have hl (g : G) (y : W) : e.symm (W.ρ g y) = V.ρ g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,he,underlying_comm,← he,e.apply_symm_apply]
  let inv : W ⟶ V := ⟨FGModuleCat.ofHom e.symm.toLinearMap,
    fun g => FGModuleCat.hom_ext (LinearMap.ext (hl g))⟩
  refine ⟨⟨inv,?_,?_⟩⟩
  · apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  · apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact e.apply_symm_apply y
theorem rank_strict {V : FDRep ℂ G} {A B : Subobject V} (h : A < B) :
    Module.finrank ℂ (A : FDRep ℂ G) < Module.finrank ℂ (B : FDRep ℂ G) := by
  have hLe := h.le
  let f := Subobject.ofLE A B hLe
  let : Mono f := mono_of_mono_fac (Subobject.ofLE_arrow hLe)
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective (underlying_injective f)) ?_
  intro he
  have : IsIso f := mono_of_eq_dim_isIso f he
  apply h.not_ge
  apply Subobject.le_of_comm (CategoryTheory.inv f)
  have hE : f ≫ B.arrow = A.arrow := Subobject.ofLE_arrow hLe
  rw [← hE, IsIso.inv_hom_id_assoc]
theorem exists_simple_subobject (h : ¬ IsZero V) :
    ∃ Z : Subobject V, Z ≠ ⊥ ∧ Simple (Z : FDRep ℂ G) := by
  classical
  let := Subobject.nontrivial_of_not_isZero h
  let P (n : ℕ) := ∃ Z : Subobject V, Z ≠ ⊥ ∧ Module.finrank ℂ (Z : FDRep ℂ G) = n
  have hP : ∃ n, P n := ⟨_,⊤,top_ne_bot,rfl⟩
  obtain ⟨Z,hz,hd⟩ := Nat.find_spec hP
  refine ⟨Z,hz, (subobject_simple_iff_isAtom Z).mpr ⟨hz,?_⟩⟩
  intro Y hY
  by_contra hn
  have hdim := rank_strict hY
  rw [hd] at hdim
  exact (Nat.not_lt_of_ge (Nat.find_min' hP (show P _ from ⟨Y,hn,rfl⟩))) hdim
end end MAIS.O5Regular end section namespace MAIS.O5Regular noncomputable section
open CategoryTheory LinearMap
variable {G : Type} [Group G] [Fintype G]
variable {V W : FDRep ℂ G}
omit [Fintype G] in
private theorem hom_comm (f : W ⟶ V) (g : G) (x : W) :
    f.hom.hom.hom (W.ρ g x) = V.ρ g (f.hom.hom.hom x) :=
  DFunLike.congr_fun (congrArg (fun e => e.hom.hom) (f.comm g)) x
/-- Averaging a linear retraction of a mono. -/
private theorem mono_split (f : W ⟶ V) [Mono f] : ∃ g : V ⟶ W, f ≫ g = 𝟙 W := by
  have hf : Function.Injective f.hom.hom.hom :=
    (Rep.mono_iff_injective ((forget₂ (FDRep ℂ G) (Rep ℂ G)).map f)).mp inferInstance
  obtain ⟨b,hb⟩ := f.hom.hom.hom.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  let t := (Fintype.card G : ℂ)⁻¹
  let L : V →ₗ[ℂ] W := t • ∑ g : G, W.ρ g⁻¹ ∘ₗ b ∘ₗ V.ρ g
  have he (x : V) : L x = t • ∑ g : G, W.ρ g⁻¹ (b (V.ρ g x)) := by
    simp only [L,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply]
  have hc (a : G) (x : V) : L (V.ρ a x) = W.ρ a (L x) := by
    rw [he,he,map_smul,map_sum]
    congr 1
    refine Fintype.sum_bijective (· * a) (Group.mulRight_bijective a) _ _ fun g => ?_
    simp only [mul_inv_rev,← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel_left]
  refine ⟨⟨FGModuleCat.ofHom L,fun a => FGModuleCat.hom_ext (LinearMap.ext (hc a))⟩,?_⟩
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change L (f.hom.hom.hom x) = x
  have hb' (z : W) : b (f.hom.hom.hom z) = z := DFunLike.congr_fun hb z
  have hr (g : G) : W.ρ g⁻¹ (b (V.ρ g (f.hom.hom.hom x))) = x := by
    rw [← hom_comm f,hb',← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    rfl
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he]
  simp only [hr, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    t,inv_mul_cancel₀ hn,one_smul]
def charPair (φ ψ : G → ℂ) := (Fintype.card G : ℂ)⁻¹ * ∑ g, φ g * ψ g⁻¹
theorem charPair_rank (V W : FDRep ℂ G) :
    charPair V.character W.character = (Module.finrank ℂ (W ⟶ V) : ℂ) := by
  let : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [charPair, Nat.card_eq_fintype_card] using
    FDRep.scalar_product_char_eq_finrank_equivariant W V
theorem norm_one_simple (V : FDRep ℂ G)
    (h : charPair V.character V.character = 1) : Simple V := by
  rw [charPair_rank] at h
  have hd : Module.finrank ℂ (V ⟶ V) = 1 := by exact_mod_cast h
  have : Nontrivial (V ⟶ V) := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ (V ⟶ V))
  have hi : 𝟙 V ≠ 0 := by
    intro H
    obtain ⟨f,hf⟩ := exists_ne (0 : V ⟶ V)
    exact hf (by rw [← Category.id_comp f,H,Limits.zero_comp])
  constructor
  intro W f hf
  constructor
  · intro i h0
    apply hi
    exact (IsIso.inv_hom_id f).symm.trans ((congrArg (fun q => inv f ≫ q) h0).trans Limits.comp_zero)
  · intro hn
    obtain ⟨g,hg⟩ := mono_split f
    obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_ne_zero' (K:=ℂ) (𝟙 V) hi).mp hd (g ≫ f)
    have hs : c • f = f := by
      have hl := congrArg (fun t : V ⟶ V => f ≫ t) he
      simpa only [Linear.comp_smul,Category.comp_id,← Category.assoc,hg,Category.id_comp] using hl
    have hc : c = 1 := smul_left_injective ℂ hn (hs.trans (one_smul ℂ f).symm)
    rw [hc,one_smul] at he
    exact ⟨⟨g,hg,he.symm⟩⟩
/-- Remove an irreducible summand detected by its character pairing. -/
theorem peel (V W : FDRep ℂ G) [Simple W]
    (h : charPair V.character W.character ≠ 0) :
    ∃ Z : FDRep ℂ G, Z.character = V.character - W.character := by
  rw [charPair_rank] at h
  have hn : Module.finrank ℂ (W ⟶ V) ≠ 0 := by exact_mod_cast h
  have : Nontrivial (W ⟶ V) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨f,hf⟩ := exists_ne (0 : W ⟶ V)
  have : Mono f := mono_of_ne_zero_from_simple hf
  obtain ⟨g,hg⟩ := mono_split f
  let F : W →ₗ[ℂ] V := f.hom.hom.hom
  let D : V →ₗ[ℂ] W := g.hom.hom.hom
  have hF (a : G) (x : W) : F (W.ρ a x) = V.ρ a (F x) := hom_comm f a x
  have hD (a : G) (x : V) : D (V.ρ a x) = W.ρ a (D x) := hom_comm g a x
  have hg' (x : W) : D (F x) = x :=
    DFunLike.congr_fun (congrArg (fun e => e.hom.hom.hom) hg) x
  let K : Submodule ℂ V := LinearMap.ker D
  have hc (a : G) (x : V) (hx : x ∈ K) : V.ρ a x ∈ K := by
    change D x = 0 at hx
    change D (V.ρ a x) = 0
    rw [hD,hx,map_zero]
  let ρ : Representation ℂ G K := {
    toFun := fun a => (V.ρ a).restrict (hc a)
    map_one' := by ext; simp
    map_mul' := by intro a b; ext; simp }
  let B : V →ₗ[ℂ] V := LinearMap.id - F ∘ₗ D
  let p : V →ₗ[ℂ] K := B.codRestrict K (fun x => by
    change D (x - F (D x)) = 0
    rw [map_sub,hg',sub_self])
  refine ⟨FDRep.of ρ,?_⟩
  funext a
  change LinearMap.trace ℂ K (ρ a) = LinearMap.trace ℂ V (V.ρ a) - LinearMap.trace ℂ W (W.ρ a)
  have hr : ρ a = p ∘ₗ (V.ρ a ∘ₗ K.subtype) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.ρ a x = V.ρ a x - F (D (V.ρ a x))
    have he : D (V.ρ a x) = 0 := hc a x x.property
    rw [he,map_zero,sub_zero]
  have h₁ : (V.ρ a ∘ₗ K.subtype) ∘ₗ p = V.ρ a - (V.ρ a ∘ₗ F) ∘ₗ D := by
    apply LinearMap.ext
    intro x
    exact map_sub (V.ρ a) x (F (D x))
  have h₂ : D ∘ₗ (V.ρ a ∘ₗ F) = W.ρ a := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hF,hg']
  rw [hr,trace_comp_comm',h₁,map_sub,trace_comp_comm' D,h₂]
end end MAIS.O5Regular end section
open CategoryTheory CategoryTheory.Limits namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Group G] [Fintype G]
omit [Fintype G] in
theorem char_zero_of_rank_zero {V : FDRep ℂ G} (h : Module.finrank ℂ V = 0) :
    V.character = 0 := by
  let : Subsingleton V := Module.finrank_zero_iff.mp h
  funext g
  change LinearMap.trace ℂ V (V.ρ g) = 0
  rw [show V.ρ g = 0 from Subsingleton.elim _ _,map_zero]
theorem decompose (V : FDRep ℂ G) :
    ∃ L : List (FDRep ℂ G), (∀ W ∈ L, Simple W) ∧ (L.map FDRep.character).sum = V.character := by
  let P (n : ℕ) := ∀ V : FDRep ℂ G, Module.finrank ℂ V = n →
    ∃ L : List (FDRep ℂ G), (∀ W ∈ L, Simple W) ∧ (L.map FDRep.character).sum = V.character
  suffices h : ∀ n, P n from h _ V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hv
    by_cases hn : n = 0
    · exact ⟨[],by simp,(char_zero_of_rank_zero (hv.trans hn)).symm⟩
    have hz : ¬ IsZero V := by
      intro H
      apply hn
      have h := (IsZero.iff_id_eq_zero V).mp H
      have : Subsingleton V := ⟨fun x y => by
        have hx : x = 0 := DFunLike.congr_fun (congrArg (fun g => g.hom.hom.hom) h) x
        have hy : y = 0 := DFunLike.congr_fun (congrArg (fun g => g.hom.hom.hom) h) y
        exact hx.trans hy.symm⟩
      exact hv.symm.trans (Module.finrank_zero_iff.mpr inferInstance)
    obtain ⟨S,hs,hSimple⟩ := exists_simple_subobject hz
    let W := (S : FDRep ℂ G)
    let : Simple W := hSimple
    let f : W ⟶ V := S.arrow
    have hf : f ≠ 0 := by
      intro H
      exact hs ((Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_bot_iff_zero.mpr H))
    have : Nontrivial (W ⟶ V) := ⟨⟨f,0,hf⟩⟩
    have hpair : charPair V.character W.character ≠ 0 := by
      rw [charPair_rank]
      exact Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos_iff.mpr inferInstance))
    obtain ⟨Z,hZ⟩ := peel V W hpair
    have hdimW : 0 < Module.finrank ℂ W := by
      by_contra! h
      let : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      apply hf
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rw [show x = 0 from Subsingleton.elim (α:=W) _ _,map_zero,map_zero]
    have hdim' := congrFun hZ 1
    simp only [FDRep.char_one,Pi.sub_apply] at hdim'
    have hdim (Q : FDRep ℂ G) : ((Module.finrank ℂ Q : ℂ)).re = Module.finrank ℂ Q :=
      Complex.natCast_re _
    have hh := congrArg Complex.re hdim'
    simp only [Complex.sub_re,hdim] at hh
    have hZlt : Module.finrank ℂ Z < n := by
      have ht : (0:ℝ) < Module.finrank ℂ W := by exact_mod_cast hdimW
      have he : (Module.finrank ℂ V : ℝ) = n := by exact_mod_cast hv
      exact_mod_cast (show (Module.finrank ℂ Z : ℝ) < n by linarith)
    obtain ⟨L,hL,hCh⟩ := ih _ hZlt Z rfl
    refine ⟨W::L,?_,?_⟩
    · intro U hU
      rcases List.mem_cons.mp hU with rfl|hU
      · infer_instance
      · exact hL _ hU
    · rw [List.map_cons,List.sum_cons,hCh,hZ,add_sub_cancel]
end end MAIS.O5Regular end section
open CategoryTheory CategoryTheory.Limits namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Group G] [Fintype G]
theorem charpair_characters (V W : FDRep ℂ G) [Simple V] [Simple W] :
    charPair V.character W.character =
      if V.character = W.character then (1:ℂ) else 0 := by
  classical
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h1 (X Y : FDRep ℂ G) [Simple X] [Simple Y] :
      charPair X.character Y.character = if Nonempty (X ≅ Y) then (1:ℂ) else 0 := by
    simpa only [charPair, Nat.card_eq_fintype_card, Nat.cast_one, Nat.cast_zero] using
      FDRep.char_orthonormal X Y
  by_cases h : Nonempty (V ≅ W)
  · have he := FDRep.char_iso h.some
    rw [if_pos he,h1,if_pos h]
  · have he : V.character ≠ W.character := fun eq => by
      have h' := h1 V W
      rw [eq,h1,if_pos ⟨Iso.refl W⟩,if_neg h] at h'
      exact one_ne_zero h'
    rw [if_neg he,h1,if_neg h]
theorem charpair_add (φ ψ θ : G → ℂ) :
    charPair (φ+ψ) θ = charPair φ θ + charPair ψ θ := by
  unfold charPair
  simp_rw [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
theorem charpair_zero (ψ : G → ℂ) : charPair 0 ψ = 0 := by simp [charPair]
theorem charpair_regular [DecidableEq G] (W : FDRep ℂ G) :
    charPair (regular G).character W.character = (Module.finrank ℂ W : ℂ) := by
  classical
  unfold charPair
  simp_rw [regular_char,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ 1),inv_one,FDRep.char_one,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]
theorem decomp_count (L : List (FDRep ℂ G)) (hL : ∀ W ∈ L, Simple W)
    (W : FDRep ℂ G) [Simple W] :
    charPair (L.map FDRep.character).sum W.character =
      ((L.filter (fun V => @decide (V.character = W.character) (Classical.propDecidable _))).length : ℂ) := by
  classical
  induction L with
  | nil => simp [charpair_zero]
  | cons x L ih =>
    haveI : Simple x := hL x (List.mem_cons_self)
    have hL' : ∀ V ∈ L, Simple V := fun v hv => hL v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons,List.sum_cons,charpair_add,charpair_characters,ih hL']
    by_cases h : x.character = W.character
    · simp [h,add_comm]
    · simp [h]
theorem regular_decomp :
    ∃ L : List (FDRep ℂ G), (∀ W ∈ L, Simple W) ∧
      (L.map FDRep.character).sum = (regular G).character ∧
      ∀ W : FDRep ℂ G, Simple W →
        (L.filter (fun V => @decide (V.character = W.character) (Classical.propDecidable _))).length =
          Module.finrank ℂ W := by
  classical
  obtain ⟨L,hL,hC⟩ := decompose (regular G)
  refine ⟨L,hL,hC,?_⟩
  intro W hw
  letI := hw
  have he := (decomp_count L hL W).symm
  rw [hC,charpair_regular] at he
  exact_mod_cast he
end end MAIS.O5Regular end section
open CategoryTheory Set Finset namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Group G] [Fintype G]
def IrredChar (φ : G → ℂ) : Prop :=
  ∃ V : FDRep ℂ G, Simple V ∧ V.character = φ
def NontrivialIrredChar (φ : G → ℂ) : Prop := IrredChar φ ∧ φ ≠ 1
theorem trivial_character :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = 1 := by
  let V := FDRep.of (Representation.trivial ℂ G ℂ)
  have hV : V.character = 1 := by
    funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    simp
  have h : charPair V.character V.character = 1 := by
    rw [hV]
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [charPair,Pi.one_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ hn
  exact ⟨V,norm_one_simple V h,hV⟩
theorem simple_rank_pos (V : FDRep ℂ G) [Simple V] : 0 < Module.finrank ℂ V := by
  by_contra! hn
  letI : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  have hZ : V.character = 0 := by
    funext g
    change LinearMap.trace ℂ V (V.ρ g) = 0
    rw [show V.ρ g = 0 from Subsingleton.elim _ _,map_zero]
  have H := charpair_characters V V
  rw [if_pos rfl,hZ,charpair_zero] at H
  exact zero_ne_one H
private theorem count_map (L : List (FDRep ℂ G)) (φ : G → ℂ) :
    ((L.map FDRep.character : List (G → ℂ))).count φ =
      (L.filter (fun V => @decide (V.character = φ) (Classical.propDecidable _))).length := by
  classical
  induction L with
  | nil => rfl
  | cons U L ih =>
    by_cases h : U.character = φ <;> simp [h,ih]
theorem catalog [DecidableEq G] :
    ∃ (Q : Finset (G → ℂ)) (d : (G → ℂ) → ℕ),
      (∀ φ, φ ∈ Q ↔ NontrivialIrredChar φ) ∧
      (∀ φ ∈ Q, ∀ V : FDRep ℂ G, Simple V → V.character = φ → d φ = Module.finrank ℂ V) ∧
      (∀ g : G, ∑ φ ∈ Q, (d φ : ℝ) * (φ g).re =
        (if g = 1 then (Fintype.card G : ℝ) else 0) - 1) := by
  classical
  obtain ⟨L,hL,hReg,hCount⟩ := regular_decomp (G:=G)
  let C : Multiset (G → ℂ) := (L.map FDRep.character : List (G → ℂ))
  let R := C.toFinset
  let d (φ : G → ℂ) := C.count φ
  have hc (V : FDRep ℂ G) (hV : Simple V) : d V.character = Module.finrank ℂ V := by
    change Multiset.count V.character (↑(L.map FDRep.character) : Multiset _) = _
    rw [Multiset.coe_count]
    exact (count_map L V.character).trans (hCount V hV)
  have hcover (φ : G → ℂ) : φ ∈ R ↔ IrredChar φ := by
    constructor
    · intro h
      have he : φ ∈ L.map FDRep.character := by simpa [R,C] using h
      obtain ⟨V,hV,rfl⟩ := List.mem_map.mp he
      exact ⟨V,hL V hV,rfl⟩
    · rintro ⟨V,hV,rfl⟩
      letI := hV
      exact Multiset.mem_toFinset.mpr ((Multiset.count_pos).mp (by change 0 < d V.character; rw [hc V hV]; exact simple_rank_pos V))
  obtain ⟨V,hV,hV1⟩ := trivial_character (G:=G)
  have hOne : (1 : G → ℂ) ∈ R := (hcover 1).mpr ⟨V,hV,hV1⟩
  have hdOne : d 1 = 1 := by
    have h := hc V hV
    rw [hV1] at h
    have h' : (Module.finrank ℂ V : ℂ) = 1 := by
      rw [← FDRep.char_one, hV1,Pi.one_apply]
    exact h.trans (by exact_mod_cast h')
  have hsum : (∑ φ ∈ R, d φ • φ) = (regular G).character := by
    have h := congrArg (Multiset.sumAddMonoidHom : Multiset (G → ℂ) →+ (G → ℂ))
      (Multiset.toFinset_sum_count_nsmul_eq C)
    have h' : (∑ φ ∈ R, d φ • φ) = C.sum := by
      simpa only [map_sum,map_nsmul,Multiset.coe_sumAddMonoidHom,Multiset.sum_singleton,R,d] using h
    exact h'.trans hReg
  refine ⟨R.erase 1,d,?_,?_,?_⟩
  · intro φ
    simp [hcover,NontrivialIrredChar,and_comm]
  · intro φ _ V hV hEq
    rw [← hEq]
    exact hc V hV
  intro g
  have he := congrArg (fun f : G → ℂ => (f g).re) hsum
  rw [← Finset.add_sum_erase _ _ hOne, hdOne, one_nsmul] at he
  simp only [Pi.add_apply,Pi.one_apply,Complex.add_re,Complex.one_re,
    Finset.sum_apply,Complex.re_sum,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,regular_char,apply_ite Complex.re,
    Complex.zero_re] at he
  linarith
end end MAIS.O5Regular end section
open Set Filter Topology MeasureTheory MAIS.SelectionRadial MAIS.SelectionNonzeroLimit MAIS.SelectionPositiveBarrier MAIS.SelectionAllOff MAIS.SelectionLaw MAIS.SelectionNonDirac
open scoped NNReal ENNReal namespace MAIS.O5Regular noncomputable section
variable (G : Type) [Group G] [Fintype G] [DecidableEq G]
def chars : Finset (G → ℂ) := (catalog (G:=G)).choose
def dim : (G → ℂ) → ℕ := (catalog (G:=G)).choose_spec.choose
def paired (φ : G → ℂ) : Finset (G → ℂ) := by
  classical
  exact {φ,star φ}
abbrev Species := ↥(chars G)
def labels : Finset (Finset (G → ℂ)) := by
  classical
  exact (chars G).image (paired G)
abbrev Key := ↥(labels G)
noncomputable instance : DecidableEq (Key G) := Classical.decEq _
def labelOf (φ : Species G) : Key G := by
  classical
  exact ⟨paired G φ.val,Finset.mem_image_of_mem _ φ.property⟩
variable {I : Type} [Fintype I] [Nonempty I] [Nontrivial G]
def weight (q : Params I G) : Key G → ℝ :=
  spectralWeight (labelOf G) Subtype.val (centeredLogits q)
end end MAIS.O5Regular end section
open scoped InnerProductSpace
open Set Finset Submodule MAIS.SelectionNonzeroLimit MAIS.SelectionSupport namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Fintype G]
abbrev ComplexTable (G : Type) := G → G → G → ℂ
abbrev TableSpace (G : Type) [Fintype G] := EuclideanSpace ℂ (G × G × G)
def scale (G : Type) [Fintype G] : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ)^3)
def table (u : ComplexTable G) : TableSpace G :=
  WithLp.toLp ((2 : ℕ) : ENNReal) fun (x : G × G × G) => u x.1 x.2.1 x.2.2 / (scale G : ℂ)
def asComplex (v : LogitTable G) : ComplexTable G := fun a b c => v a b c
variable [Group G]
def tensor (χ : G → ℂ) : TableSpace G :=
  table fun a b c => χ (a*b*c⁻¹)
section Projection
variable {J K : Type*} [Fintype J] [DecidableEq K]
variable (χ : J → G → ℂ) (labels : J → K)
end Projection end end MAIS.O5Regular end section
open scoped InnerProductSpace
open Finset Set MAIS.SelectionNonzeroLimit MAIS.SelectionRadial namespace MAIS.O5Regular noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
theorem tensor_is_orthonormal :
    Orthonormal ℂ (tensor ∘ (Subtype.val : Species G → G → ℂ)) := by sorry
variable {I : Type} [Fintype I]
theorem weight_is_paper_projection (p : Params I G) (k : Key G) :
    weight G p k =
      ‖(Submodule.span ℂ (k.val.image tensor : Set (TableSpace G))).orthogonalProjection
        (table (asComplex (MAIS.SelectionNonzeroLimit.normalize (centeredLogits p))))‖ := by sorry
end end MAIS.O5Regular end section
open Set Filter Topology MeasureTheory MAIS.SelectionRadial MAIS.SelectionNonzeroLimit
open MAIS.SelectionSupport namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]
variable [DecidableEq G]
/-- The three endpoint cases in the manuscript, after the constant
rescaling a=1 combines the nonzero parameter endpoint with the nonzero
exponential or resonant logit profile. -/
def HasTerminalLogits (p : ℝ → Params I G) : Prop :=
  (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
  ∃ (a : ℝ → ℝ) (V : LogitTable G), (∀ᶠ t in atTop, 0 < a t) ∧ V ≠ 0 ∧
    Tendsto (fun t => a t • centeredLogits (p t)) atTop (𝓝 V)
omit [DecidableEq G] in
theorem terminal_nonzero_parameter {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} {p₀ : Params I G} (hn : p₀ ≠ 0)
    (hcrit : 0 ∈ clarke rate p₀) (hp : Tendsto p atTop (𝓝 p₀)) :
    HasTerminalLogits p := by sorry
end end MAIS.O5Regular end section
open CategoryTheory Finset Matrix
open scoped MatrixGroups namespace MAIS.O5SL2 noncomputable section
section Concrete
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
end Concrete
local instance primeTwoPalomar : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev F512 := GaloisField 2 9
end end MAIS.O5SL2 end section
open Finset MAIS.Decay MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
def quadraticLogits (p : Params I G) (a b c : G) : ℝ :=
  ∑ i, (p.1 i a + p.2.1 i b)^2 * p.2.2 i c
def quadraticCentered (p : Params I G) : LogitTable G :=
  fun a b c => center (quadraticLogits p a b) c
theorem label_surj (k : Key G) : ∃ i : Species G, labelOf G i = k := by
  classical
  obtain ⟨φ,hφ,hE⟩ := Finset.mem_image.mp k.2
  exact ⟨⟨φ,hφ⟩,Subtype.ext hE⟩
def quadraticCutoff (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  ((2 : ℕ) : ℝ) / ((Fintype.card G : ℝ) * Real.sqrt (((2 : ℕ) : ℝ)*(Fintype.card G : ℝ)+((14 : ℕ) : ℝ)) *
    Real.sqrt (Fintype.card (Species G) : ℝ))
end end MAIS.O5Regular end section
open Set Finset MeasureTheory MAIS.Decay MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial MAIS.SelectionLaw
open scoped MatrixGroups namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
def physicalCentered (quadratic : Bool) (p : Params I G) : LogitTable G :=
  if quadratic then quadraticCentered p else centeredLogits p
theorem SL2_F512_finite_cutoff_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Unique I] [Fintype (SL(2,MAIS.O5SL2.F512))]
    [DecidableEq (SL(2,MAIS.O5SL2.F512))] (quadratic : Bool)
    (p : Ω → Params I (SL(2,MAIS.O5SL2.F512))) :
    law μ (1/200 : ℝ)
      (fun x => spectralWeight (labelOf (SL(2,MAIS.O5SL2.F512)))
        (Subtype.val : Species (SL(2,MAIS.O5SL2.F512)) → _)
        (physicalCentered quadratic (p x))) = Measure.dirac ∅ := by sorry
end end MAIS.O5Regular end section
open Finset CategoryTheory MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
def classDegree (k : Key G) := dim G (label_surj k).choose.val
theorem grouped_physical_rankM_bound (q : Params I G) (activation : Bool) (k : Key G) :
    spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (physicalCentered activation q) k ≤
      Real.sqrt ((k.val.card : ℝ)*(Fintype.card I : ℝ)) / (classDegree k : ℝ) := by sorry
end end MAIS.O5Regular end section
open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight coordinate)
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Finset namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
variable [DecidableEq I]
def quadraticObjective (rate : ℝ) (p : Params I G) : ℝ :=
  tableMean (fun a b => crossEntropy (quadraticLogits p a b) (a*b)) + rate * normSq p
end end MAIS.O5Regular end section
open MAIS.SelectionRadial MAIS.SelectionNonzeroLimit MAIS.SelectionSupport
open MAIS.Decay Filter Set MeasureTheory
open scoped Topology NNReal ENNReal namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
def quadraticWeight (p : Params I G) (k : Key G) : ℝ :=
  spectralWeight (labelOf G) (Subtype.val : Species G → G → ℂ) (quadraticCentered p) k
end end MAIS.O5Regular end section
open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight coordinate)
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Filter Set MeasureTheory
open scoped Topology Interval namespace MAIS.O5Regular noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
omit [DecidableEq G] [DecidableEq I] in
def quadraticReachable (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  {L | ∃ (x : ℕ → Params I G) (D : ℕ → Params I G →L[ℝ] ℝ),
    Tendsto x atTop (𝓝 p) ∧ Tendsto D atTop (𝓝 L) ∧
      ∀ n, HasFDerivAt (quadraticObjective rate) (D n) (x n)}
omit [DecidableEq G] [DecidableEq I] in
def quadraticClarke (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  closure (convexHull ℝ (quadraticReachable rate p))
omit [DecidableEq G] [DecidableEq I] in
/-- Absolute continuity in its integral representation; the derivative
need only satisfy the actual Clarke inclusion almost everywhere. -/
def QuadraticIntegralPath (rate : ℝ) (p v : ℝ → Params I G) : Prop :=
  letI : MeasureTheory.OuterMeasureClass (Measure ℝ) ℝ := MeasureTheory.Measure.instOuterMeasureClass
  ContinuousOn p (Ici 0) ∧
  (∀ t ≥ 0, IntervalIntegrable v volume 0 t ∧
    (∫ u in 0..t, v u) = p t - p 0) ∧
  ∀ᵐ t : ℝ, 0 < t → -euclideanCovector (v t) ∈ quadraticClarke rate (p t)
end end MAIS.O5Regular end section
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionExponentialEnvelope MAIS.SelectionNonzeroLimit
open MAIS.O5Exponential MAIS.SelectionFaceTaylor namespace MAIS.O5ExponentialAngular noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
theorem terminalLogits_on_nonresonant_zero_collapse (rate T L : ℝ)
    (p v : ℝ → Params I G) (hL : 0 < L)
    (hpos : ∀ t ≥ T, 0 < normSq (p t)) (hp : ContinuousOn p (Ici T))
    (hp0 : Tendsto p atTop (𝓝 0))
    (hgap : Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 L))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    MAIS.O5Regular.HasTerminalLogits p := by sorry
end end MAIS.O5ExponentialAngular end section
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionScaleGap MAIS.O5Exponential namespace MAIS.O5ExponentialAngular noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
def normalizedCorrelation (p : Params I G) : ℝ :=
  let x := direction p
  networkCorrelation x.1 x.2.1 x.2.2
end end MAIS.O5ExponentialAngular end section
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionFaceProjection MAIS.SelectionTaylorRemainder MAIS.SelectionAngularVelocity
open MAIS.O5ExponentialAngular MAIS.O5Regular MAIS.O5ResonantTaylor MAIS.O5SlopeUniform namespace MAIS.O5AnalyticSlope noncomputable section
def AnalyticLocalSlope (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Prop :=
  ∀ (F : E → ℝ) (x : E), AnalyticAt ℝ F x →
    ∃ (R : ℝ), 0 < R ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∃ (C : ℝ), 0 < C ∧
      ∀ y : E, dist y x ≤ R → |F y-F x|^α ≤ C*‖gradient F y‖
def SmallFiniteDimensionalAnalyticSlope : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E], AnalyticLocalSlope E
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end end MAIS.O5AnalyticSlope end section
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionNonzeroLimit
open MAIS.O5ExponentialAngular MAIS.O5AnalyticSlope MAIS.O5ResonantData MAIS.O5ResonantMultiFace
open MAIS.O5WeightedAngularLimit MAIS.O5Regular namespace MAIS.O5ResonantEndpoint noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
theorem terminalLogits_on_resonant_zero_collapse (rate T : ℝ) (p v : ℝ → Params I G)
    (hKL : SmallFiniteDimensionalAnalyticSlope)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    HasTerminalLogits p := by sorry
end end MAIS.O5ResonantEndpoint end section
open Filter Set InnerProductSpace
open scoped Topology Interval
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionUniformFace
open MAIS.SelectionFaceOperator MAIS.SelectionEnergy MAIS.O5ExponentialAngular MAIS.O5Regular
open MAIS.O5AnalyticSlope namespace MAIS.O5ReluAnalyticSlope noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
theorem relu_parameter_limit_of_analytic_slope (rate T : ℝ)
    (hRate : 0 < rate) (hKL : SmallFiniteDimensionalAnalyticSlope)
    (p v : ℝ → Params I G) (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ q : Params I G, Tendsto p atTop (𝓝 q) := by sorry
end end MAIS.O5ReluAnalyticSlope end section
open Filter MeasureTheory
open scoped Topology NNReal ENNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionPositiveBarrier
open MAIS.O5Regular MAIS.O5ReluSelection MAIS.O5SlopeCoordinates
open MAIS.SelectionNonzeroLimit MAIS.SelectionNonDirac namespace MAIS.O5Native noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
  [DecidableEq G] [Nontrivial G] [Nonempty I]
theorem original_relu_selection
    {rate : ℝ} (hRate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hm : ∀ t, Measurable (fun s => p s t))
    (htraj : ∀ s, p s 0 = MAIS.SelectionAllOff.init s ∧ Traj rate (p s) (v s)) :
    ∃ (limit : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (exceptions : Set ℝ),
      exceptions.Countable ∧
      (∀ ε ∉ exceptions, IsProbabilityMeasure (MAIS.SelectionLaw.law
        (MAIS.SelectionAllOff.law τ) ε limit) ∧
        ∀ event, Tendsto (fun t : ℝ => MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε
          (fun x => weight G (p x t)) event) atTop
          (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit event))) ∧
      ∀ ε ∉ exceptions, 0 < ε →
        ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2) →
        0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
        ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ∧
        MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ≤
          1 - ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) ∧
        ∀ S : Set (Key G), MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit ≠
          Measure.dirac S := by sorry
theorem original_square_selection
    {rate : ℝ} (hRate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hflow : ∀ x, QuadraticIntegralPath rate (p x) (v x))
    (hmeas : ∀ t, Measurable (fun x => p x t)) :
    ∃ (B : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ x k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B x k))) ∧
      ∀ ε ∉ E, IsProbabilityMeasure (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B) ∧
        (∀ S, Tendsto (fun t : ℝ =>
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε (fun x => quadraticWeight (p x t)) S)
          atTop (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B S))) ∧
        (0 < ε → ε < quadraticCutoff G →
          ∀ S : Set (Key G), 0 < MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B {S}) := by sorry
end end MAIS.O5Native end section
open CategoryTheory Filter MeasureTheory MAIS.Decay MAIS.O5Regular MAIS.SelectionLaw MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
open scoped MatrixGroups Topology namespace MAIS.O5OriginalEdgeCases noncomputable section
/-- For any path, every time and every cutoff, the original detector
has no candidate class. This covers both activations and their time limits. -/
theorem trivial_group_law {G : Type} [Group G] [Fintype G] [DecidableEq G]
    [Subsingleton G] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℝ)
    (w : Ω → Key G → ℝ) : law μ ε w = Measure.dirac ∅ := by sorry
theorem catalog_degree_charTwo {K : Type} [Field K] [Fintype K] [CharP K 2]
    [Fintype (SL(2,K))] [DecidableEq (SL(2,K))] (i : Species (SL(2,K))) :
    Fintype.card K - 1 ≤ dim (SL(2,K)) i.val := by sorry
local instance primeTwoPalomar : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem prescribed_positive_cutoff_examples (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      let K := GaloisField 2 n
      letI : Fintype (SL(2,K)) := Fintype.ofFinite _
      letI : DecidableEq (SL(2,K)) := Classical.decEq _
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (activation : Bool) (p : Ω → Params (Fin 1) (SL(2,K))),
        law μ ε (fun x => spectralWeight (labelOf (SL(2,K)))
          (Subtype.val : Species (SL(2,K)) → _)
          (physicalCentered activation (p x))) = Measure.dirac ∅ := by sorry
end end MAIS.O5OriginalEdgeCases end section
open Filter MeasureTheory Set MAIS.Decay MAIS.O5Regular MAIS.O5SlopeCoordinates MAIS.SelectionRadial MAIS.SelectionPositiveBarrier MAIS.SelectionNonzeroLimit MAIS.SelectionLaw MAIS.SelectionAllOff MAIS.SelectionNonDirac
open scoped Topology NNReal ENNReal MatrixGroups namespace MAIS.O5OriginalStatements noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
def NormalizedTerminal (V : ℝ → LogitTable G) : Prop :=
  (∀ᶠ t in atTop, V t = 0) ∨
    ∃ L, logitNorm L = 1 ∧ Tendsto (fun t => normalize (V t)) atTop (𝓝 L)
theorem original_relu_terminal {rate : ℝ} (hr : 0 < rate) {p v : ℝ → Params I G}
    (h : Traj rate p v) : HasTerminalLogits p := by sorry
theorem original_relu_normalized_terminal {rate : ℝ} (hr : 0 < rate) {p v : ℝ → Params I G}
    (h : Traj rate p v) : NormalizedTerminal (centeredLogits ∘ p) := by sorry
variable [DecidableEq G]
theorem original_square_normalized_terminal {rate : ℝ} (hr : 0 < rate)
    {p v : ℝ → Params I G} (h : QuadraticIntegralPath rate p v) :
    NormalizedTerminal (quadraticCentered ∘ p) := by sorry
variable [Nontrivial G] [Nonempty I]
theorem original_relu_ae_key_stabilization {τ : ℝ≥0} {rate : ℝ} (hr : 0 < rate)
    (p v : Seed I G → ℝ → Params I G) (hm : ∀ t, Measurable (fun s => p s t))
    (h : ∀ s, Traj rate (p s) (v s)) :
    ∃ (L : Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ s k, Tendsto (fun t => weight G (p s t) k) atTop (𝓝 (L s k))) ∧
      ∀ ε ∉ E, ∀ᵐ s ∂(SelectionAllOff.law τ),
        ∀ᶠ t in atTop, keySet ε (fun x => weight G (p x t)) s = keySet ε L s := by sorry
theorem original_relu_empty_bounds_all_times {τ : ℝ≥0} (hτ : 0 < τ)
    {rate ε : ℝ} (hr : 0 < rate) (he : 0 < ε)
    (hsmall : ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2))
    (p v : Seed I G → ℝ → Params I G)
    (hm : ∀ t, Measurable (fun s => p s t))
    (h : ∀ s, p s 0 = init s ∧ Traj rate (p s) (v s))
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := SelectionAllOff.law (I:=I) (G:=G) τ
    let ν := SelectionLaw.law μ ε (fun x => weight G (p x t))
    0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
      ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤ ν {∅} ∧
      ν {∅} ≤ 1 - ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) := by sorry
end end MAIS.O5OriginalStatements end
