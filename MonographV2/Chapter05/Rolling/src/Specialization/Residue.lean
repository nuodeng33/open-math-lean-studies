module

public import Specialization.Flag

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

variable {K : Type} [Field K] {O : ValuationSubring K} {a b : K}
  {p q : K[X]} {i j : ℕ}

def IntegralCoeffs (O : ValuationSubring K) (p : K[X]) :=
  ∀ i, p.coeff i ∈ O

def VanishAbove (O : ValuationSubring K) (p : K[X]) (j : ℕ) :=
  ∀ i, j < i → p.coeff i ∈ O.nonunits

structure Degree (O : ValuationSubring K) (p : K[X]) (j : ℕ) : Prop where
  integral : IntegralCoeffs O p
  high : VanishAbove O p j
  unit : p.coeff j ∉ O.nonunits

lemma small_right (ha : a ∈ O.nonunits) (hb : b ∈ O) : a*b ∈ O.nonunits := by
  rw [mul_comm]
  exact small_mul hb ha

lemma sum_small {ι : Type} (S : Finset ι) (f : ι → K) (h : ∀ i ∈ S, f i ∈ O.nonunits) :
    ∑ i ∈ S, f i ∈ O.nonunits := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact O.nonunits.zero_mem
  | @insert i S fresh ih =>
    rw [Finset.sum_insert fresh]
    exact O.nonunits.add_mem (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma unit_mul (ha : a ∉ O.nonunits) (hb : b ∉ O.nonunits) : a*b ∉ O.nonunits := by
  obtain ⟨na,ia⟩ := unscale ha
  obtain ⟨nb,ib⟩ := unscale hb
  rw [O.mem_nonunits_iff_or,mul_inv_rev]
  exact not_or.mpr ⟨mul_ne_zero na nb,not_not.mpr (O.toSubring.mul_mem ib ia)⟩

lemma IntegralCoeffs.sub (hp : IntegralCoeffs O p) (hq : IntegralCoeffs O q) :
    IntegralCoeffs O (p-q) := by
  intro i
  rw [coeff_sub]
  exact O.toSubring.sub_mem (hp _) (hq _)

lemma IntegralCoeffs.scale (hp : IntegralCoeffs O p) (ha : a ∈ O) :
    IntegralCoeffs O (a • p) := by
  intro i
  rw [smul_eq_C_mul,coeff_C_mul]
  exact O.toSubring.mul_mem ha (hp _)

lemma IntegralCoeffs.mul (hp : IntegralCoeffs O p) (hq : IntegralCoeffs O q) :
    IntegralCoeffs O (p*q) := by
  intro k
  rw [coeff_mul]
  exact O.toSubring.sum_mem fun _ _ => O.toSubring.mul_mem (hp _) (hq _)

lemma Degree.mul (hp : Degree O p i) (hq : Degree O q j) : Degree O (p*q) (i+j) := by
  have small {u v : ℕ} (h : i+j ≤ u+v) (ne : (u,v) ≠ (i,j)) :
      p.coeff u*q.coeff v ∈ O.nonunits := by
    by_cases first : i < u
    · exact small_right (hp.high _ first) (hq.integral v)
    apply small_mul (hp.integral u)
    apply hq.high
    simp only [Ne,Prod.mk.injEq] at ne
    omega
  refine ⟨hp.integral.mul hq.integral,?_,?_⟩
  · intro k lt
    rw [coeff_mul]
    apply sum_small
    rintro ⟨u,v⟩ mem
    have eq : u+v=k := Finset.mem_antidiagonal.mp mem
    exact small (by omega) (by simp only [Ne,Prod.mk.injEq];omega)
  rw [coeff_mul,←Finset.add_sum_erase _ _ (show (i,j) ∈ Finset.antidiagonal (i+j) from
    Finset.mem_antidiagonal.mpr rfl)]
  intro bad
  have rest : (∑ a ∈ (Finset.antidiagonal (i+j)).erase (i,j), p.coeff a.1*q.coeff a.2)
      ∈ O.nonunits := by
    apply sum_small
    rintro ⟨u,v⟩ mem
    obtain ⟨ne,hit⟩ := Finset.mem_erase.mp mem
    exact small (Finset.mem_antidiagonal.mp hit).ge ne
  have hit := O.nonunits.sub_mem bad rest
  rw [add_sub_cancel_right] at hit
  exact unit_mul hp.unit hq.unit hit

end
end MultiplicationBudget.Specialization
