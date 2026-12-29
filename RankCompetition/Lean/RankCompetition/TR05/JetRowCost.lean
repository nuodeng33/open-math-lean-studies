module

public import RankCompetition.TR05.JetAngular
public import RankCompetition.TR05.JetRowSize

/-!
The cost in each row consists of all value coefficients, one fewer angular direction per active center, and one mark per initial row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {J I : Type} [DecidableEq J] [Fintype I] {b : I → ℕ} (D : Placement b J)

def rowCost (h : ℕ) (a : J) :=
  (∑ i, b i) + (participants D a).card * (h-1) + (fiber D.home a).card

theorem at_least_two (a : J) (i : I) (hi : i ∈ participants D a) :
    2 ≤ radialCount D a i := by
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  have := j.isLt
  unfold radialCount
  split
  · omega
  next hn =>
    have he : j.val ≠ 0 := fun he => hn ((D.first i j he).symm.trans hj)
    omega

theorem rowCost_eq {h : ℕ} (hh : 0 < h) (a : J) :
    rowCost D h a + 2 * (participants D a).card =
      (participants D a).card * (1+h) + ∑ i, radialCount D a i := by
  have e : (∑ i, radialCount D a i) = (∑ i, b i) + (fiber D.home a).card := by
    unfold radialCount fiber
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [rowCost,e,show 1+h = (h-1)+2 by omega,mul_add]
  omega

variable [Fintype J]

theorem participant_sum : ∑ a, (participants D a).card = ∑ i, b i := by
  have he (a : J) : (participants D a).card =
      ∑ i, if ∃ j, D.row i j = a then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hh : (univ.filter fun a => ∃ j, D.row i j = a) = univ.image (D.row i) := by
    ext a; simp
  rw [← sum_filter,hh,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ (D.row i).injective,
    card_univ,Fintype.card_fin]

theorem rowCost_sum (h : ℕ) :
    ∑ a, rowCost D h a =
      (∑ i, b i) * (Fintype.card J + (h-1)) + Fintype.card I := by
  have hc : ∑ a, (fiber D.home a).card = Fintype.card I := by
    simpa using weights D.home (fun _ => 1)
  unfold rowCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,← sum_mul,
    participant_sum,hc,mul_comm (Fintype.card J),mul_add]

end RankCompetition.TR05.Jet
