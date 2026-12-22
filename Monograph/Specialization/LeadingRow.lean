module

public import Specialization.Basis

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {O : ValuationSubring K} {V : Space K} {D : Finset ℕ}
  {v : ℕ → K[X]} {i j : ℕ} {p : K[X]}

def coordinates (D : Finset ℕ) (p : K[X]) (i : D) := p.coeff i.val

def normalize (p : K[X]) (i : ℕ) := (p.coeff i)⁻¹ • p

lemma coeff_normalize (p : K[X]) (i j : ℕ) :
    (normalize p i).coeff j = p.coeff j / p.coeff i := by
  rw [normalize,smul_eq_C_mul,coeff_C_mul,div_eq_mul_inv,mul_comm]

lemma Table.degree_mem (h : Table O V D v) (hp : p ∈ V) (rise : Degree O p j) :
    j ∈ D := by
  by_contra outside
  apply rise.unit
  have eq := congrArg (fun q : K[X] => q.coeff j) (h.recover hp)
  change (assemble D v p.coeff).coeff j = _ at eq
  rw [←eq,assemble,finsetSum_coeff]
  apply sum_small
  intro i hi
  rw [smul_eq_C_mul,coeff_C_mul]
  rcases lt_or_ge i j with lt|le
  · exact small_mul (rise.integral i) (h.smaller i hi _ lt)
  exact small_right (rise.high _ (lt_of_le_of_ne le (fun he => outside (he.symm ▸ hi))))
    (h.integral _ hi _)

lemma Table.normalized (h : Table O V D v) (hp : p ∈ V) {a : D}
    (lead : Leading O (coordinates D p) a) : Degree O (normalize p a.val) a.val := by
  let q := normalize p a.val
  have mem : q ∈ V := V.smul_mem _ hp
  have integrals : ∀ i ∈ D, q.coeff i ∈ O := by
    intro i hi
    unfold q
    rw [coeff_normalize]
    exact lead.integral ⟨i,hi⟩
  change Degree O q a.val
  constructor
  · intro j
    have eq := congrArg (fun r : K[X] => r.coeff j) (h.recover mem)
    change (assemble D v q.coeff).coeff j = _ at eq
    rw [←eq,assemble,finsetSum_coeff]
    refine O.toSubring.sum_mem ?_
    intro i hi
    exact (h.integral i hi).scale (integrals i hi) j
  · intro j high
    have eq := congrArg (fun r : K[X] => r.coeff j) (h.recover mem)
    change (assemble D v q.coeff).coeff j = _ at eq
    rw [←eq,assemble,finsetSum_coeff]
    apply sum_small
    intro i hi
    rw [smul_eq_C_mul,coeff_C_mul]
    rcases lt_or_ge i j with lt|le
    · exact small_mul (integrals i hi) (h.smaller i hi _ lt)
    apply small_right _ (h.integral _ hi _)
    unfold q
    rw [coeff_normalize]
    exact lead.small ⟨i,hi⟩ (high.trans_le le)
  unfold q
  rw [coeff_normalize,div_self (show p.coeff a.val ≠ 0 from lead.nz)]
  exact unit_survives _

end
end MultiplicationBudget.Specialization
