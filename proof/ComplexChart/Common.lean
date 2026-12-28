module

public import ComplexChart.Weights

/-! Pointwise constructibility and one common principal open for all four coefficient charts. -/
@[expose] public section
namespace MultiplicationBudget.ComplexChart
open Filter Topology MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

theorem pointwise_constructible {K ι σ : Type*} [Field K] [IsAlgClosed K]
    [Finite ι] [Finite σ] (P : ι → MvPolynomial σ K) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial ι K)), IsConstructible S ∧
      Set.range (points P) = (pointToPoint (k := K)) ⁻¹' S := by
  refine ⟨Set.range (PrimeSpectrum.comap (aeval P).toRingHom),
    PrimeSpectrum.isConstructible_range_comap (finite_presentation P),?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨pointToPoint (k := K) x,?_⟩
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    apply Ideal.ext
    intro q
    rw [Ideal.mem_comap]
    change aeval P q ∈ vanishingIdeal K {x} ↔ q ∈ vanishingIdeal K {points P x}
    rw [mem_vanishingIdeal_singleton_iff,mem_vanishingIdeal_singleton_iff,
      aeval_eq_eval,aeval_eq_eval,substitute]
  · exact lift_point P y

lemma ContainsPrincipal.inter {U V : Set Vec} (h : ContainsPrincipal U)
    (g : ContainsPrincipal V) : ContainsPrincipal (U ∩ V) := by
  obtain ⟨p,hp,h₁⟩ := h
  obtain ⟨q,hq,h₂⟩ := g
  refine ⟨p*q,mul_ne_zero hp hq,fun v hv => ?_⟩
  change eval v (p*q) ≠ 0 at hv
  rw [map_mul] at hv
  exact ⟨h₁ (left_ne_zero_of_mul hv),h₂ (right_ne_zero_of_mul hv)⟩

def common : Set Vec :=
  exactImage .product20 expanded ∩
    (exactImage .square16 weights35 ∩ (exactImage .product20 weights35 ∩ exactImage .product24 weights35))

theorem common_principal : ContainsPrincipal common :=
  manuscript_open.inter ((all_open .square16).inter
    ((all_open .product20).inter (all_open .product24)))

theorem common_dense : Dense common := common_principal.dense

open Polynomial in
theorem actual_circuit (v : Vec) (hv : v ∈ common) :
    ∃ w : Fin 34 → ℂ, w 29 = 5 ∧
      let p := Chart.circuit (Polynomial.C ∘ w) Polynomial.X
      p.natDegree = 32 ∧ Computes (inputs ℂ) 6 p ∧ coeffs p = v := by
  obtain ⟨x,hx⟩ := hv.1
  refine ⟨points weights34 x,fixed29 x,?_⟩
  have h : Chart.embed34 (Polynomial.C ∘ points weights34 x) =
      fun i => Polynomial.C (points expanded x i) := by
    rw [embed_eval]
    funext i
    fin_cases i <;> first | rfl | exact (map_zero Polynomial.C).symm
  rw [Chart.embedded_circuit,h]
  exact hx

open Polynomial in
theorem same_degree_with_fixed_slot (p : ℂ[X]) (hp : p.natDegree = 32)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Fin 34 → ℂ, w 29 = 5 ∧
      let q := Chart.circuit (Polynomial.C ∘ w) Polynomial.X
      q.natDegree = p.natDegree ∧ Computes (inputs ℂ) 6 q ∧
        dist (coeffs q) (coeffs p) < ε ∧ ∀ s, coeffs q ∈ exactImage s weights35 := by
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (common_dense (coeffs p)) ε hε
  obtain ⟨w,hw,hdeg,hc,he⟩ := actual_circuit v hv
  refine ⟨w,hw,hdeg.trans hp.symm,hc,?_,?_⟩
  · rw [he,dist_comm]
    exact hd
  · rw [he]
    intro s
    cases s with
    | square16 => exact hv.2.1
    | product20 => exact hv.2.2.1
    | product24 => exact hv.2.2.2

end
end MultiplicationBudget.ComplexChart
