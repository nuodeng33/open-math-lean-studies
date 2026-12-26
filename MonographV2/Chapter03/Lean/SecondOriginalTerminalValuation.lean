import SecondOriginalTerminalLabels
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

namespace MultiplicationBudget.PencilTwist.Terminal
open MF25.BGenericSquare Polynomial
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 23000
variable {A : Type} [CommRing A] [Algebra (L 31)[X] A] (q : Ideal A)
  [q.IsMaximal] [q.LiesOver (origin (L 31))]
local notation "T" => Localization.AtPrime q
local notation "κ" => IsLocalRing.ResidueField T
variable [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)]

/-- The surviving exchanged scale is measured inside the original
local ring. A unit multiple of its square has even ramification index. -/
theorem square_ramification (μ : T) (hne : μ≠0)
    (hs : Associated (algebraMap (L 31)[X] T X) (μ^2)) :
    ∃ n : ℕ, q.ramificationIdx (L 31)[X] = 2*n := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨n,u,h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ
  refine ⟨n,?_⟩
  apply Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (origin (L 31)) q
  rw [origin_span,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_eq_span_singleton.mpr hs,←Ideal.span_singleton_pow,h,
    Ideal.span_singleton_mul_left_unit u.isUnit,←Ideal.span_singleton_pow,
    ←(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,←pow_mul,mul_comm n 2]

variable [CharZero (IsLocalRing.ResidueField (Localization.AtPrime q))]
local notation "Y" => physicalLabels q

theorem terminal_chart_weight (swap : Bool) (d a b f s x u η h β p c₀ d₀ : κ)
    (hf : 2*f/3=0) (hs : -f+2*s=0) (hu : u-x/2=0)
    (hx : -x/3+2*(W Y swap d/Q Y swap)*h/3=0)
    (he : -2*p*f/3-η/3+p^2*s=0)
    (ha : -8*a-2*f-3*p*s+c₀*h=0)
    (hb : -8*a+b-2*f/3-p*f-2*p*s+η/2+d₀*h=0)
    (hβ : f*u-x*s-x^2/3+(W Y swap d/Q Y swap)*h*x+V Y swap d/Q Y swap*h^2+β/3=0)
    (maximum : ¬ (h=0 ∧ f=0 ∧ s=0 ∧ η=0 ∧ x=0 ∧ u=0 ∧ a=0 ∧ b=0 ∧ β=0))
    (exchanged : β ≠ 0 → swap=true ∧ ∃ μ : T, μ≠0 ∧
      Associated (algebraMap (L 31)[X] T X) (μ^2)) :
    Even (q.ramificationIdx (L 31)[X] * q.inertiaDeg (L 31)[X]) := by
  obtain ⟨A',B',C',D',hn,hq,hw,hv,hd⟩ := coefficients_over_labels (physicalLabels_degree q).1 swap
  refine terminal_prime_weight q (lowSlot swap) A' B' C' D' hn d a b f s x u η h β p c₀ d₀
    hf hs hu ?_ he ha hb ?_ maximum ?_
  · rw [hw,hq]
    exact hx
  · rw [hw,hq,hv,hd]
    unfold W V at hβ
    linear_combination hβ
  · intro hne
    obtain ⟨_,μ,hμ,hm⟩ := exchanged hne
    obtain ⟨n,h⟩ := square_ramification q μ hμ hm
    exact ⟨n,by omega⟩

#print axioms square_ramification
#print axioms terminal_chart_weight
end
end MultiplicationBudget.PencilTwist.Terminal

namespace MultiplicationBudget.PencilTwist.Terminal
open MF25.BGenericSquare Polynomial IsDedekindDomain WithZero
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000
abbrev Base := Polynomial (L 31)
variable {A M : Type} [CommRing A] [IsDedekindDomain A] [Algebra Base A]
    [Module.IsTorsionFree Base A] [Field M] [Algebra A M] [IsFractionRing A M]
    (q : HeightOneSpectrum A) [q.asIdeal.LiesOver (origin (L 31))]

/-- The ratio is in the original fraction field. The target parameter
is the image of the polynomial variable in the original base ring. -/
theorem ratio_square_order (c t : M)
    (hs : q.valuation M (algebraMap A M (algebraMap Base A X)) =
      (q.valuation M (c/t^2))^2) :
    ∃ r : ℤ, (q.asIdeal.ramificationIdx Base:ℤ)=2*r := by
  let p : HeightOneSpectrum Base := ⟨origin (L 31),inferInstance,origin_ne⟩
  let : q.asIdeal.LiesOver p.asIdeal := inferInstanceAs (q.asIdeal.LiesOver (origin (L 31)))
  have h := p.intValuation_liesOver q X
  rw [p.intValuation_singleton X_ne_zero origin_span,←q.valuation_of_algebraMap (K:=M),hs] at h
  have hm : q.valuation M (c/t^2) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2≠0)] at h
    exact pow_ne_zero _ exp_ne_zero h
  rw [←exp_log hm,←exp_nsmul,←exp_nsmul,exp_inj,Int.nsmul_eq_mul,Int.nsmul_eq_mul] at h
  exact ⟨-log (q.valuation M (c/t^2)),by omega⟩
#print axioms ratio_square_order
end
end MultiplicationBudget.PencilTwist.Terminal

namespace MultiplicationBudget.PencilTwist.Terminal
open MF25.BGenericSquare Polynomial IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
variable {A M : Type} [CommRing A] [IsDedekindDomain A] [Algebra Base A]
    [Module.IsTorsionFree Base A] [Field M] [Algebra A M] [IsFractionRing A M]
    (q : HeightOneSpectrum A) [q.asIdeal.LiesOver (origin (L 31))]
local notation "T" => Localization.AtPrime q.asIdeal
local notation "κ" => IsLocalRing.ResidueField T
variable [CharZero (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal))]
local notation "Y" => physicalLabels q.asIdeal

/-- The two charts use different bases of the active direction. The residue
degree is that of the prime of the original normalization. The order in the
second case is calculated on c/t² in its own fraction field. -/
theorem terminal_valuation_weight (c t : M) (swap : Bool) (d a b f s x u η h β p c₀ d₀ : κ)
    (hf : 2*f/3=0) (hs : -f+2*s=0) (hu : u-x/2=0)
    (hx : -x/3+2*(W Y swap d/Q Y swap)*h/3=0)
    (he : -2*p*f/3-η/3+p^2*s=0)
    (ha : -8*a-2*f-3*p*s+c₀*h=0)
    (hb : -8*a+b-2*f/3-p*f-2*p*s+η/2+d₀*h=0)
    (hβ : f*u-x*s-x^2/3+(W Y swap d/Q Y swap)*h*x+V Y swap d/Q Y swap*h^2+β/3=0)
    (maximum : ¬ (h=0 ∧ f=0 ∧ s=0 ∧ η=0 ∧ x=0 ∧ u=0 ∧ a=0 ∧ b=0 ∧ β=0))
    (exchanged : β ≠ 0 → swap=true ∧
      q.valuation M (algebraMap A M (algebraMap Base A X)) =
        (q.valuation M (c/t^2))^2) :
    Even (q.asIdeal.ramificationIdx Base * q.asIdeal.inertiaDeg Base) := by
  obtain ⟨A',B',C',D',hn,hq,hw,hv,hd⟩ := coefficients_over_labels (physicalLabels_degree q.asIdeal).1 swap
  refine terminal_prime_weight q.asIdeal (lowSlot swap) A' B' C' D' hn d a b f s x u η h β p c₀ d₀
    hf hs hu ?_ he ha hb ?_ maximum ?_
  · rw [hw,hq]
    exact hx
  · rw [hw,hq,hv,hd]
    unfold W V at hβ
    linear_combination hβ
  · intro hne
    obtain ⟨r,hr⟩ := ratio_square_order q c t (exchanged hne).2
    change (q.asIdeal.ramificationIdx (L 31)[X] : ℤ) = 2*r at hr
    exact ⟨r, by rw [hr]; ring⟩

#print axioms terminal_valuation_weight
end
end MultiplicationBudget.PencilTwist.Terminal
