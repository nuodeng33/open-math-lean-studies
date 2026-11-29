import MatrixCertificates.MultiplicationClassifyResult
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card

/-! An odd geometric fibre criterion for the degree-32 density problem.

The complex points counted here are effective parameters for a specified
coefficient map and domain. Real effective parameters must lift to actual real
weights of one of the three charts. The original 35-weight presentation has
redundant coordinates; its raw fibres are not required to be finite. -/

namespace MultiplicationBudget.OddFiber
open Polynomial
open scoped ComplexConjugate

/-- Pair the non-fixed elements of a stable finite set using an involution. -/
theorem exists_fixed_of_odd {α : Type*} (S : Set α) (f : α → α)
    (hf : Function.Involutive f) (stable : Set.MapsTo f S S)
    (finite : S.Finite) (odd : Odd S.ncard) : ∃ x ∈ S, f x = x := by
  classical
  by_contra! h
  have prod : ∏ _x ∈ finite.toFinset, (-1 : ℤ) = 1 := by
    apply Finset.prod_involution (fun x _ => f x)
    · intros; norm_num
    · intro x hx _
      exact h x (finite.mem_toFinset.mp hx)
    · intro x hx
      exact finite.mem_toFinset.mpr (stable (finite.mem_toFinset.mp hx))
    · exact fun x _ => hf x
  rw [Set.ncard_eq_toFinset_card _ finite] at odd
  simp [odd.neg_one_pow] at prod

noncomputable section
variable {ι : Type*}

def complexify (x : ι → ℝ) : ι → ℂ := fun j => x j

def conjugate (z : ι → ℂ) : ι → ℂ := fun j => conj (z j)

/-- Exact real point, without choosing an ordering of the complex roots. -/
theorem real_point_of_odd (S : Set (ι → ℂ)) (stable : Set.MapsTo conjugate S S)
    (finite : S.Finite) (odd : Odd S.ncard) : ∃ x : ι → ℝ, complexify x ∈ S := by
  have inv : Function.Involutive (conjugate (ι := ι)) := by
    intro z; funext j; simp [conjugate]
  obtain ⟨z, hz, eq⟩ := exists_fixed_of_odd S conjugate inv stable finite odd
  have real : complexify (fun j => (z j).re) = z := by
    funext j
    exact Complex.conj_eq_iff_re.mp (congrFun eq j)
  exact ⟨_, real.symm ▸ hz⟩

abbrev Rows (ι : Type*) := Fin 33 → MvPolynomial ι ℝ

/-- The full fibre in a specified effective domain, with all output coefficients imposed. -/
def fiber (rows : Rows ι) (domain : Set (ι → ℂ)) (v : Fin 33 → ℝ) : Set (ι → ℂ) :=
  {z | z ∈ domain ∧ ∀ i, MvPolynomial.eval₂Hom Complex.ofRealHom z (rows i) = (v i : ℂ)}

theorem fiber_stable (rows : Rows ι) (domain : Set (ι → ℂ))
    (stable : Set.MapsTo conjugate domain domain) (v : Fin 33 → ℝ) :
    Set.MapsTo conjugate (fiber rows domain v) (fiber rows domain v) := by
  rintro z ⟨hz, eq⟩
  refine ⟨stable hz, fun i => ?_⟩
  have same : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x
    exact Complex.conj_ofReal x
  have h := MvPolynomial.map_eval₂Hom Complex.ofRealHom z (starRingEnd ℂ) (rows i)
  rw [same, eq i] at h
  simpa [conjugate] using h.symm

def goodTargets (rows : Rows ι) (domain : Set (ι → ℂ)) : Set (Fin 33 → ℝ) :=
  {v | v (Fin.last 32) ≠ 0 ∧ (fiber rows domain v).Finite ∧ Odd (fiber rows domain v).ncard}

/-- This hypothesis is an explicit interface to the real raw chart. It allows
real lifts to depend on choices and does not require a global polynomial section. -/
def RealLift (s : Rank32.Shape) (rows : Rows ι) (domain : Set (ι → ℂ)) : Prop :=
  ∀ x : ι → ℝ, complexify x ∈ domain → ∃ t : Fin 35 → ℝ, ∀ i : Fin 33,
    MvPolynomial.eval x (rows i) = (Rank32.wire s (fun j => C (t j)) X).coeff i

theorem goodTargets_subset (s : Rank32.Shape) (rows : Rows ι) (domain : Set (ι → ℂ))
    (stable : Set.MapsTo conjugate domain domain) (lift : RealLift s rows domain) :
    goodTargets rows domain ⊆ Classify32.dominantOutputs := by
  rintro v ⟨lead, finite, odd⟩
  obtain ⟨x, hx, eq⟩ := real_point_of_odd _ (fiber_stable rows domain stable v) finite odd
  obtain ⟨t, ht⟩ := lift x hx
  refine ⟨lead, s, t, fun i => ?_⟩
  rw [← ht i]
  apply Complex.ofReal_injective
  have h := MvPolynomial.map_eval₂Hom (RingHom.id ℝ) x Complex.ofRealHom (rows i)
  exact (eq i).symm.trans h.symm

/-- An odd effective fibre on a Euclidean dense set of leading-nonzero real
targets suffices via the verified three-chart classification. -/
theorem dSix_eq_32_of_dense_odd_fibers (s : Rank32.Shape) (rows : Rows ι)
    (domain : Set (ι → ℂ)) (stable : Set.MapsTo conjugate domain domain)
    (lift : RealLift s rows domain)
    (dense : ∀ v : Fin 33 → ℝ, v (Fin.last 32) ≠ 0 → v ∈ closure (goodTargets rows domain)) :
    dSix = 32 := by
  apply Classify32.dSix_eq_32_iff_three_charts.mpr
  exact fun v lead => closure_mono (goodTargets_subset s rows domain stable lift) (dense v lead)

/-- Polynomial weights on a lower-dimensional chart produce the 33 rows of the
actual wire over the coefficient ring of effective real parameters. -/
def wireRows (s : Rank32.Shape) (w : Fin 35 → MvPolynomial ι ℝ) : Rows ι :=
  fun i => (Rank32.wire s (fun j => C (w j)) X).coeff i

theorem wireRows_realLift (s : Rank32.Shape) (w : Fin 35 → MvPolynomial ι ℝ)
    (domain : Set (ι → ℂ)) : RealLift s (wireRows s w) domain := by
  intro x _
  refine ⟨fun j => MvPolynomial.eval x (w j), fun i => ?_⟩
  let e := MvPolynomial.eval x
  let φ := Polynomial.mapRingHom e
  have m := Rank32.wire_map s φ φ.map_add φ.map_mul (fun j => C (w j)) X
  have param : φ ∘ (fun j => C (w j)) = fun j => C (e (w j)) := by
    funext j; simp [φ]
  rw [param] at m
  have arg : φ X = X := by simp [φ]
  rw [arg] at m
  exact (Polynomial.coeff_map (p := Rank32.wire s (fun j => C (w j)) X) (f := e) i).symm.trans
    (congrArg (fun p => p.coeff i) m)

/-- The real-lift obligation is automatic for polynomial weight
parametrizations. Any of the three valid circuit schedules may be selected. -/
theorem dSix_eq_32_of_odd_wire_fibers (s : Rank32.Shape) (w : Fin 35 → MvPolynomial ι ℝ)
    (domain : Set (ι → ℂ)) (stable : Set.MapsTo conjugate domain domain)
    (dense : ∀ v : Fin 33 → ℝ, v (Fin.last 32) ≠ 0 →
      v ∈ closure (goodTargets (wireRows s w) domain)) : dSix = 32 :=
  dSix_eq_32_of_dense_odd_fibers s _ domain stable (wireRows_realLift s w domain) dense

/-- A square 33-coordinate chart for the actual wire. At the quartic stage
one factor has zero linear term. At the octic stage the two quadratic-term
weights differ by one, as in the real section for the compressed generator. -/
def normalizedWeights (i : Fin 35) : MvPolynomial (Fin 33) ℝ :=
  if i.val = 0 then MvPolynomial.X 0
  else if i.val = 1 then 0
  else if i.val = 2 then MvPolynomial.X 1
  else if i.val = 3 then MvPolynomial.X 3 + 1
  else MvPolynomial.X ⟨i.val - 2, by omega⟩

/-- In particular, a dense odd-fibre proof for this concrete square input chart
would settle the problem. No parity or density hypothesis is asserted here. -/
theorem dSix_eq_32_of_product20_normalized
    (dense : ∀ v : Fin 33 → ℝ, v (Fin.last 32) ≠ 0 →
      v ∈ closure (goodTargets (wireRows .product20 normalizedWeights) Set.univ)) :
    dSix = 32 :=
  dSix_eq_32_of_odd_wire_fibers .product20 normalizedWeights Set.univ (fun _ _ => trivial) dense

end
end MultiplicationBudget.OddFiber

#print axioms MultiplicationBudget.OddFiber.dSix_eq_32_of_dense_odd_fibers
#print axioms MultiplicationBudget.OddFiber.dSix_eq_32_of_odd_wire_fibers
#print axioms MultiplicationBudget.OddFiber.dSix_eq_32_of_product20_normalized
