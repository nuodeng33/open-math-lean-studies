import Mathlib.Tactic.LinearCombination
import SecondOriginalTerminalWeight
import BGenericSquare.Fields

namespace MF25.ReflectionSecondTerminal

variable {K : Type*} [Field K] [CharZero K]

theorem terminal (a b f s X U E h β q v p C D : K)
    (hf : 2*f/3 = 0) (hs : -f + 2*s = 0)
    (hu : U - X/2 = 0) (hx : -X/3 + 2*q*h/3 = 0)
    (he : -2*p*f/3 - E/3 + p^2*s = 0)
    (ha : -8*a - 2*f - 3*p*s + C*h = 0)
    (hb : -8*a + b - 2*f/3 - p*f - 2*p*s + E/2 + D*h = 0)
    (hβ : f*U - X*s - X^2/3 + q*h*X + v*h^2 + β/3 = 0) :
    f = 0 ∧ s = 0 ∧ E = 0 ∧ X = 2*q*h ∧ U = q*h ∧ β = -(2*q^2 + 3*v)*h^2 ∧
    (h = 0 → f = 0 ∧ s = 0 ∧ E = 0 ∧ X = 0 ∧ U = 0 ∧ a = 0 ∧ b = 0 ∧ β = 0) := by
  have hf0 : f = 0 := by linear_combination 3 * hf / 2
  have hs0 : s = 0 := by linear_combination (hs + hf0) / 2
  rw [hf0, hs0] at he
  have he0 : E = 0 := by linear_combination -3 * he
  have hx' : X = 2*q*h := by linear_combination -3 * hx
  rw [hx'] at hu
  have hu' : U = q*h := by linear_combination hu
  rw [hf0, hs0, hx'] at hβ
  have hβ' : β = -(2*q^2 + 3*v)*h^2 := by linear_combination 3 * hβ
  refine ⟨hf0, hs0, he0, hx', hu', hβ', ?_⟩
  intro hh
  rw [hf0, hs0, hh] at ha hb
  rw [he0] at hb
  have ha0 : a = 0 := by linear_combination -ha / 8
  have hb0 : b = 0 := by linear_combination hb - ha
  simp [hf0, hs0, he0, hx', hu', ha0, hb0, hβ', hh]

theorem even_order (l m : ℤ) (he : 2*l = 4*m) : Even l :=
  ⟨m, by omega⟩

#print axioms terminal
#print axioms even_order

end MF25.ReflectionSecondTerminal

namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

variable {I E : Type} [Field E] [CharZero E]

/-- The last eight equations of the intermediate range. The maximal scale
must have a nonzero determining coordinate. For a surviving exchanged chart
the order of c/t² is taken in the original integer valuation. -/
theorem terminal_system_weight {y : I → E} (hy : AlgebraicIndependent ℚ y) (j : I)
    (Q w v u : generated (away y j)) (hq : Q ≠ 0)
    (d a b f s X U η h β p C D : E)
    (hf : 2*f/3=0) (hs : -f+2*s=0) (hu : U-X/2=0)
    (hx : -X/3+2*(((w:E)-(Q:E)*d)/(Q:E))*h/3=0)
    (he : -2*p*f/3-η/3+p^2*s=0)
    (ha : -8*a-2*f-3*p*s+C*h=0)
    (hb : -8*a+b-2*f/3-p*f-2*p*s+η/2+D*h=0)
    (hβ : f*U-X*s-X^2/3+(((w:E)-(Q:E)*d)/(Q:E))*h*X+
      (((v:E)+(u:E)*d-(Q:E)*d^2+y j)/(Q:E))*h^2+β/3=0)
    (maximum : ¬ (h=0 ∧ f=0 ∧ s=0 ∧ η=0 ∧ X=0 ∧ U=0 ∧ a=0 ∧ b=0 ∧ β=0))
    (e : ℕ) (exchanged : β ≠ 0 → ∃ r : ℤ, 2*(e:ℤ)=4*r) :
    Even (e * Module.finrank ↥(generated y) E) := by
  let W := (w:E)-(Q:E)*d
  let V := (v:E)+(u:E)*d-(Q:E)*d^2+y j
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := MF25.ReflectionSecondTerminal.terminal
    a b f s X U η h β (W/(Q:E)) (V/(Q:E)) p C D hf hs hu hx he ha hb hβ
  have hh : h ≠ 0 := fun z => maximum ⟨z,h₂ z⟩
  refine terminal_weight hy j Q w v u hq d h β hh ?_ e ?_
  · change β = - (2*(W/(Q:E))^2+3*V/(Q:E))*h^2
    rw [h₁]
    ring
  · intro hz
    obtain ⟨r,hr⟩ := exchanged hz
    exact ⟨r,by omega⟩

#print axioms terminal_system_weight
end
end MultiplicationBudget.PencilTwist

/-! The coefficient field in the last quadratic test is the actual
image of the original independent labels at the parameter prime. -/
namespace MultiplicationBudget.PencilTwist
open MF25.BGenericSquare Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

theorem variable_field (n : ℕ) : generated (vars n) = ⊤ := by
  let D := generated (vars n)
  let c : P n →ₐ[ℚ] D := MvPolynomial.aeval (inside (vars n))
  have hc : D.val.comp c = IsScalarTower.toAlgHom ℚ (P n) (L n) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show c=MvPolynomial.aeval (inside (vars n)) by rfl,MvPolynomial.aeval_X]
    rfl
  have hbase (p : P n) : algebraMap (P n) (L n) p ∈ D := by
    have hh : (c p:L n) = algebraMap (P n) (L n) p := DFunLike.congr_fun hc p
    rw [←hh]
    exact (c p).property
  apply top_unique
  intro z _
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective (A:=P n) z
  rw [←hab]
  exact D.div_mem (hbase a) (hbase b)

section
variable {A : Type} [CommRing A] [Algebra (L 31)[X] A] (q : Ideal A)
  [q.IsMaximal] [q.LiesOver (origin (L 31))]
local notation "T" => Localization.AtPrime q
local notation "κ" => IsLocalRing.ResidueField T

def physicalLabels : Fin 31 → κ :=
  ((IsLocalRing.residue T).comp (ground (F:=L 31) q)) ∘ vars 31

variable [CharZero (IsLocalRing.ResidueField (Localization.AtPrime q))]

theorem physicalLabels_degree :
    AlgebraicIndependent ℚ (physicalLabels q) ∧
    q.inertiaDeg (L 31)[X] = Module.finrank ↥(generated (physicalLabels q)) κ := by
  let b := (IsLocalRing.residue T).comp (ground (F:=L 31) q)
  let φ := asRational b
  let := b.toAlgebra
  have h : AlgebraicIndependent ℚ (vars 31) :=
    labels_independent (MvPolynomial.X : Fin 31 → P 31)
      (MvPolynomial.algebraicIndependent_X (Fin 31) ℚ)
  have he : generated (physicalLabels q) = φ.fieldRange := by
    rw [AlgHom.fieldRange_eq_map,←variable_field 31]
    unfold generated
    rw [IntermediateField.adjoin_map,←Set.range_comp]
    rfl
  refine ⟨h.map' (f:=φ) b.injective,?_⟩
  rw [he]
  exact (residue_degree (F:=L 31) q).trans (range_rank (D:=κ) (F:=L 31))

theorem terminal_prime_weight (j : Fin 31)
    (Q w v u : generated (away (physicalLabels q) j)) (hq : Q ≠ 0)
    (d a b f s X U η h β p C D : κ)
    (hf : 2*f/3=0) (hs : -f+2*s=0) (hu : U-X/2=0)
    (hx : -X/3+2*(((w:κ)-(Q:κ)*d)/(Q:κ))*h/3=0)
    (he : -2*p*f/3-η/3+p^2*s=0)
    (ha : -8*a-2*f-3*p*s+C*h=0)
    (hb : -8*a+b-2*f/3-p*f-2*p*s+η/2+D*h=0)
    (hβ : f*U-X*s-X^2/3+(((w:κ)-(Q:κ)*d)/(Q:κ))*h*X+
      (((v:κ)+(u:κ)*d-(Q:κ)*d^2+physicalLabels q j)/(Q:κ))*h^2+β/3=0)
    (maximum : ¬ (h=0 ∧ f=0 ∧ s=0 ∧ η=0 ∧ X=0 ∧ U=0 ∧ a=0 ∧ b=0 ∧ β=0))
    (exchanged : β ≠ 0 → ∃ r : ℤ, 2*(q.ramificationIdx (L 31)[X]:ℤ)=4*r) :
    Even (q.ramificationIdx (L 31)[X] * q.inertiaDeg (L 31)[X]) := by
  obtain ⟨hy,hr⟩ := physicalLabels_degree q
  rw [hr]
  exact terminal_system_weight hy j Q w v u hq d a b f s X U η h β p C D
    hf hs hu hx he ha hb hβ maximum _ exchanged

#print axioms variable_field
#print axioms physicalLabels_degree
#print axioms terminal_prime_weight
end
end
end MultiplicationBudget.PencilTwist
