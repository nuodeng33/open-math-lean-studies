import TraceFormula

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

variable {U : Type*} [Ring U]

/-- Consequences of equality of the two projectors modulo nilpotents. -/
theorem same_trace (π : Matrix ι ι S →+* U)
    (hu : ∀ x, π x = 0 → IsNilpotent x)
    {P E : Matrix ι ι S} (hp : IsIdempotentElem P) (he : IsIdempotentElem E)
    (h : π P = π E) : trace P = trace E := by
  let A := P*E + (1-P)*(1-E)
  have hπ : π (1-A) = 0 := by
    simp only [A,map_sub,map_one,map_add,map_mul,h]
    have hr : π E * π E = π E := he.map π
    rw [sub_mul,one_mul,mul_sub (π E),mul_one,hr]; abel
  have hv : IsUnit A := by simpa only [sub_sub_cancel] using (hu _ hπ).isUnit_one_sub
  have ha : A * E = P * A := by
    have h₁ : (1-E)*E = 0 := by rw [sub_mul,one_mul,he.eq,sub_self]
    have h₂ : P*(1-P) = 0 := by rw [mul_sub,mul_one,hp.eq,sub_self]
    unfold A
    rw [add_mul,mul_add,mul_assoc,mul_assoc _ (1-E),h₁,he.eq,mul_zero,
      ← mul_assoc P P,← mul_assoc P (1-P),hp.eq,h₂,zero_mul]
  have ha' : (↑hv.unit : Matrix ι ι S)*E = P*(↑hv.unit : Matrix ι ι S) := by rw [hv.unit_spec,ha]
  rw [← Matrix.trace_units_conj hv.unit E,ha',mul_assoc,Units.mul_inv,mul_one]

/-- The specialization map may be arbitrary. Only its kernel exponent
and a regular rank for the central projector E are required. -/
theorem correct_rank (π : Matrix ι ι S →+* U) {q : ℕ}
    (hu : ∀ x, π x = 0 → x^(q+1) = 0)
    {A E P : Matrix ι ι S} (he : IsIdempotentElem E) (hc : π A = π E)
    (hp : Commute A P) (hi : IsIdempotentElem P) (hn : IsNilpotent (A-P)) :
    trace P = trace E := by
  have h0 : π A * (π A - 1) = 0 := by
    rw [hc,mul_sub,mul_one,(he.map π).eq,sub_self]
  have h1 : IsNilpotent (π A - π P) := by rw [← map_sub]; exact hn.map π
  have h2 : IsIdempotentElem (π A) := by rw [hc];exact he.map π
  have h3 : π P = π A :=
    (unique_correction (q := 0) (by rw [pow_one,h0]) (hp.map π) (hi.map π) h1).trans
      (unique_correction (q := 0) (by rw [pow_one,h0]) (Commute.refl _) h2
        (by rw [sub_self];exact ⟨1,pow_one _⟩)).symm
  exact same_trace π (fun x hx => ⟨q+1,hu _ hx⟩) hi he (h3.trans hc)

theorem corrected (π : Matrix ι ι S →+* U) {q : ℕ}
    (hu : ∀ x, π x = 0 → x^(q+1) = 0)
    {A E : Matrix ι ι S} (he : IsIdempotentElem E) (hc : π A = π E) :
    (A*(A-1))^(q+1) = 0 ∧
    ∃! P, Commute A P ∧ IsIdempotentElem P ∧ IsNilpotent (A-P) ∧ trace P = trace E := by
  have ha : (A*(A-1))^(q+1) = 0 := by
    apply hu
    rw [map_mul,map_sub,map_one,hc,mul_sub,mul_one,(he.map π).eq,sub_self]
  obtain ⟨P,⟨hp,hi,hn⟩,ht⟩ := existence_unique ha
  exact ⟨ha,P,⟨hp,hi,hn,correct_rank π hu he hc hp hi hn⟩,
    fun _ h => ht _ ⟨h.1,h.2.1,h.2.2.1⟩⟩

end TraceCost
end
