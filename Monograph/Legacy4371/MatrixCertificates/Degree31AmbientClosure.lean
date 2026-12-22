module

public import MatrixCertificates.MultiplicationDegree31Border
public import MatrixCertificates.MultiplicationRank32Open
public import MatrixCertificates.MultiplicationChartDiscard
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section

/-! # Full real six-product output closure

Jarlebring and Lorentzon, *The Polynomial Set Associated with a Fixed Number
of Matrix-Matrix Multiplications*, DOI 10.1137/25M1779036, define the
at-most-six output set in (1.1). Their (1.2) takes its closure before testing
all polynomials of a fixed degree. Section 2.2 specifies Zariski closure;
the real clause of Conjecture 5.2 in Section 5.3 gives the value 30.

Here the ambient space has all 65 monomial coefficients, including the
constant. The Euclidean and real vanishing-polynomial closures have separate
definitions. The existing same-degree quantity `MultiplicationBudget.dSix`
uses a different set of approximants. -/
namespace MultiplicationBudget.FullRealClosure
open Polynomial Filter Topology
noncomputable section

abbrev Ambient := Fin 65 → ℝ
def coeffs (p : ℝ[X]) : Ambient := fun i => p.coeff i

/-- Every real program with at most six multiplications, at every output degree. -/
def outputs : Set Ambient := {v | ∃ p : ℝ[X], ∃ n ≤ 6, Computes (inputs ℝ) n p ∧ v=coeffs p}

theorem output_degree_bound {p : ℝ[X]} {n : ℕ} (hn : n≤6) (prog : Computes (inputs ℝ) n p) :
    p.natDegree≤64 := by
  have bound := Normal.remaining_bound prog 1 inputs_degree_le_one
  have h : 2^n ≤ (2:ℕ)^6 := Nat.pow_le_pow_right (by decide) hn
  omega

theorem coeffs_injective_on_ambient {p q : ℝ[X]} (hp : p.natDegree≤64) (hq : q.natDegree≤64)
    (h : coeffs p=coeffs q) : p=q := by
  ext i
  by_cases hi : i<65
  · exact congrFun h ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega : 64 < i)),
        coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega : 64 < i))]

private def pad (v : Fin 33→ℝ) (i : Fin 65) : ℝ := if h : i.val<33 then v ⟨i.val,h⟩ else 0

private theorem pad_coeffs (p : ℝ[X]) (hp : p.natDegree≤32) :
    pad (Degree31Border.coords p)=coeffs p := by
  funext i
  by_cases h : i.val<33
  · simp [pad,Degree31Border.coords,coeffs,h]
  · simpa [pad,coeffs,h] using (coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega : 32 < i.val))).symm

private theorem pad_continuous : Continuous pad := by
  apply continuous_pi
  intro i
  by_cases h : i.val<33 <;> simp [pad,h] <;> fun_prop

private theorem pad_outputs : pad '' Upper.coefficientOutputs 32 ⊆ outputs := by
  rintro _ ⟨v,⟨p,n,hn,prog,deg,entries⟩,rfl⟩
  refine ⟨p,n,hn,prog,?_⟩
  rw [show v=Degree31Border.coords p from funext entries,pad_coeffs p deg.le]

/-- In the fixed 65-dimensional ambient space, even approximants of exact
degree 32 suffice for all targets of degree at most 31. -/
theorem degree_le31_mem_euclidean (p : ℝ[X]) (hp : p.natDegree≤31) : coeffs p∈closure outputs := by
  have h : Degree31Border.coords p ∈ closure (Upper.coefficientOutputs 32) :=
    leading_zero_hyperplane_in_degree32_closure (show Degree31Border.coords p (Fin.last 32)=0 from
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 31<32)))
  rw [←pad_coeffs p (hp.trans (by decide))]
  exact closure_mono pad_outputs (image_closure_subset_closure_image pad_continuous
    ⟨Degree31Border.coords p,h,rfl⟩)

/-- The common real zeros of all real coefficient polynomials vanishing
on S: the real affine Zariski closure in 65 coordinates. -/
def zariskiClosure (S : Set Ambient) : Set Ambient :=
  {v | ∀ F : MvPolynomial (Fin 65) ℝ, (∀ w∈S, MvPolynomial.eval w F=0) → MvPolynomial.eval v F=0}

theorem euclidean_subset_zariski (S : Set Ambient) : closure S ⊆ zariskiClosure S := by
  intro v hv F van
  have h : closure S ⊆ {w | MvPolynomial.eval w F = 0} :=
    closure_minimal van (isClosed_eq (MvPolynomial.continuous_eval F) continuous_const)
  exact h hv

theorem degree31_mem_both (p : ℝ[X]) (hp : p.natDegree=31) :
    coeffs p∈closure outputs ∧ coeffs p∈zariskiClosure outputs := by
  have h := degree_le31_mem_euclidean p hp.le
  exact ⟨h,euclidean_subset_zariski outputs h⟩

/-- Candidate exact target degrees in the ambient vector space of
polynomials of degree at most 64. The zero polynomial is in the output
space but has no exact natural-number degree here. -/
def coveredDegrees (S : Set Ambient) : Set ℕ :=
  {d | d≤64 ∧ ∀ p : ℝ[X], p≠0 → p.natDegree=d → coeffs p∈S}

def maxDegree (S : Set Ambient) : ℕ := sSup (coveredDegrees S)

private theorem maximum_properties {S : Set Ambient} {d : ℕ} (hd : d ∈ coveredDegrees S) :
    IsGreatest (coveredDegrees S) (maxDegree S) ∧ d≤maxDegree S := by
  have bdd : BddAbove (coveredDegrees S) := ⟨64,fun _ h=>h.1⟩
  exact ⟨⟨Nat.sSup_mem ⟨d,hd⟩ bdd,fun _ h=>le_csSup bdd h⟩,le_csSup bdd hd⟩

theorem euclidean_max_at_least_31 :
    IsGreatest (coveredDegrees (closure outputs)) (maxDegree (closure outputs)) ∧
      31≤maxDegree (closure outputs) :=
  maximum_properties ⟨by decide, fun p _ hd=>degree_le31_mem_euclidean p hd.le⟩

/-- The product20 coefficient image contains an open subset of its
33-dimensional coefficient space. Restricting a vanishing polynomial
to that subspace shows it vanishes on the whole subspace. -/
theorem degree_le32_mem_zariski (p : ℝ[X]) (hp : p.natDegree≤32) : coeffs p∈zariskiClosure outputs := by
  classical
  intro F van
  let substitution (i : Fin 65) : MvPolynomial (Fin 33) ℝ :=
    if h : i.val<33 then MvPolynomial.X ⟨i.val,h⟩ else 0
  let Q := MvPolynomial.aeval substitution F
  have ev (v : Fin 33→ℝ) : MvPolynomial.eval v Q=MvPolynomial.eval (pad v) F := by
    change MvPolynomial.aeval v (MvPolynomial.aeval substitution F) = _
    rw [MvPolynomial.comp_aeval_apply]
    change MvPolynomial.eval (fun i=>MvPolynomial.eval v (substitution i)) F=_
    have coords : (fun i=>MvPolynomial.eval v (substitution i)) = pad v := by
      funext i; by_cases h : i.val<33 <;> simp [substitution,pad,h]
    rw [coords]
  have nb := Rank32.all_coefficient_images_open .product20
  obtain ⟨U,sub,opn,center⟩ := mem_nhds_iff.mp nb
  have zero : Q=0 := by
    apply Dimension.zero_of_vanish_on_open Q opn ⟨_,center⟩
    intro v hv
    obtain ⟨t,rfl⟩ := sub hv
    rw [ev]
    apply van
    let out := Rank32.output .product20 t
    have eq : Rank32.coordinates .product20 t=Degree31Border.coords out := rfl
    rw [eq,pad_coeffs out (Rank32.output_deg _ _)]
    exact ⟨out,6,le_rfl,Rank32.output_computes _ _,rfl⟩
  rw [←pad_coeffs p hp,←ev,zero,map_zero]

theorem zariski_max_at_least_32 :
    IsGreatest (coveredDegrees (zariskiClosure outputs)) (maxDegree (zariskiClosure outputs)) ∧
      32≤maxDegree (zariskiClosure outputs) :=
  maximum_properties ⟨by decide,fun p _ hd=>degree_le32_mem_zariski p hd.le⟩

/-- The value 30 in the real clause of Jarlebring–Lorentzon Conjecture 5.2
fails both for the stated Zariski closure and for Euclidean full-output closure. -/
theorem real_conjecture_5_2_fails :
    maxDegree (zariskiClosure outputs)≠30 ∧ maxDegree (closure outputs)≠30 := by
  have hz := zariski_max_at_least_32.2
  have he := euclidean_max_at_least_31.2
  omega

#print axioms degree31_mem_both
#print axioms euclidean_max_at_least_31
#print axioms degree_le32_mem_zariski
#print axioms zariski_max_at_least_32
#print axioms real_conjecture_5_2_fails
end
end MultiplicationBudget.FullRealClosure
