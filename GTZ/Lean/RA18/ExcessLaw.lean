module

public import RA18.ExcessJoint
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A common distribution on the available support patterns. We count errors against a common word distribution, as in the weighted formulation of Section 9.8 of Structural Competition in Computation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

omit [Fintype ι] in
/-- A single probability law with a subunit sum of coordinate errors
must give a word meeting all of the prescribed coordinates. -/
theorem simultaneous {κ : Type} [Fintype κ] (U : Finset ι) (menu : κ → Finset ι)
    (p : κ → ℝ) (hp : ∀ S, 0 ≤ p S) (hs : ∑ S, p S = 1)
    (ht : ∑ i ∈ U, w i < 1)
    (hl : ∀ i ∈ U, ∑ S, (if i ∈ menu S then 0 else p S) ≤ w i) :
    ∃ S, U ⊆ menu S := by
  by_contra! hf
  have hb (S) : p S ≤ ∑ i ∈ U, if i ∈ menu S then 0 else p S := by
    obtain ⟨i,hi,hj⟩ := not_subset.mp (hf S)
    exact (ite_eq_right hj (t := (0:ℝ)) (e := p S)).symm.le.trans
      (single_le_sum (f := fun i => if i ∈ menu S then (0:ℝ) else p S)
        (fun _ _ => by split;exact le_rfl;exact hp S) hi)
  have he := sum_le_sum (s := univ) fun S _ => hb S
  rw [hs,sum_comm] at he
  exact ht.not_ge (he.trans (sum_le_sum hl))

namespace Chart
variable (P : Chart T A w)

def law (i : ι) (S : T) := P.B S i ^ 2 / (1-w i)

theorem prob (hm : Few T A w) (hc : T.card ≤ Fintype.card ι) (hn : P.Unit)
    (i : ι) : ∑ S, P.law i S = 1 := by
  have hp := sub_pos.mpr (hm.budget.lt i)
  unfold law
  rw [← sum_div,P.mass_b hm hc hn i,div_self hp.ne']

theorem omission (hm : Few T A w) (hc : T.card ≤ Fintype.card ι) (hn : P.Unit)
    (i : ι) : (∑ S, if i ∈ P.supportSet S then 0 else P.law i S) = w i := by
  have hp := sub_pos.mpr (hm.budget.lt i)
  have he (S) : (if i ∈ P.supportSet S then 0 else P.law i S) =
      P.law i S - (1-w i) * P.F S i ^ 2 := by
    simp only [P.mem_support]
    by_cases h : P.F S i = 0
    · simp [h]
    rw [ite_eq_left h,law,P.bon S i h]
    field_simp
    ring
  simp_rw [he]
  rw [sum_sub_distrib,P.prob hm hc hn,← mul_sum,hn i]
  ring

theorem identical (hm : Few T A w) (he : P.Aligned) {J : T} {i j : ι}
    (hi : i ∈ P.supportSet J) (hj : j ∈ P.supportSet J) : P.law i = P.law j := by
  have h := (P.mem_support J i).mp hi
  have k := (P.mem_support J j).mp hj
  have hp (l : ι) := sub_pos.mpr (hm.budget.lt l)
  have hv : P.value J i = P.value J j := by
    have hu := he J i j h k J
    rw [P.bon J i h,P.bon J j k,mul_assoc,mul_assoc,← pow_two,← pow_two] at hu
    exact hu
  funext S
  have hs (l) : P.law l S * P.value J l = (P.B S l * P.F J l) ^ 2 := by
    have hx := hp l
    unfold law value
    field_simp
  apply mul_right_cancel₀ (show P.value J i ≠ 0 from
    (mul_pos (hp i) (sq_pos_of_ne_zero h)).ne')
  rw [hs i,hv,hs j,he J i j h k S]

end Chart

end RA18.Weight.Excess
