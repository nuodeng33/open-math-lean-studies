module

public import RA18.ExcessLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The joint law forbids overlapping nonidentical supports. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

theorem same_support (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (he : P.Aligned) {J S : T} {i : ι}
    (hi : i ∈ P.supportSet J) (hs : i ∈ P.supportSet S) :
    P.supportSet J = P.supportSet S := by
  have hp (R) : 0 ≤ P.law i R :=
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hm.budget.lt i).le)
  have hl (j) (hj : j ∈ P.supportSet J ∪ P.supportSet S) : P.law i = P.law j := by
    rcases mem_union.mp hj with h|h
    · exact P.identical hm he hi h
    · exact P.identical hm he hs h
  have hs' : P.supportSet J ⊆ J.val := fun j h =>
    Classical.byContradiction fun hh => (P.mem_support J j).mp h (P.support J j hh)
  have hsub : P.supportSet S ⊆ P.supportSet J := by
    intro j hj
    let U := insert j (P.supportSet J)
    have hu : U.card ≤ r+1 := (card_insert_le j (P.supportSet J)).trans
      (Nat.add_le_add_right ((card_le_card hs').trans_eq (hm.rank _ J.property)) _)
    have hm' (k) (hk : k ∈ U) : k ∈ P.supportSet J ∪ P.supportSet S := by
      rcases mem_insert.mp hk with rfl|h
      · exact mem_union_right _ hj
      · exact mem_union_left _ h
    obtain ⟨V,hv⟩ := simultaneous U P.supportSet (P.law i)
      hp (P.prob hm hc hn i) (hm.budget.2 U hu) (fun k h => by
        rw [hl k (hm' k h),P.omission hm hc hn k])
    have ha := (subset_insert j (P.supportSet J)).trans hv
    have heq := eq_of_subset_of_card_le ha (P.equal_card hm he (ha hi) hi).le
    exact heq.symm ▸ hv (mem_insert_self j _)
  exact (eq_of_subset_of_card_le hsub (P.equal_card hm he hi hs).le).symm

theorem unique (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (he : P.Aligned) {J : T} {i j : ι}
    (hi : P.F J i ≠ 0) (hj : P.F J j ≠ 0) : i = j := by
  have h := (P.mem_support J i).mpr hi
  have k := (P.mem_support J j).mpr hj
  have equal (S : T) :
      P.F S i ^ 2 * (1-w i) = P.F S j ^ 2 * (1-w j) := by
    by_cases hs : P.F S i = 0
    · have ht : P.F S j = 0 := by
        by_contra ht
        have heq := P.same_support hm hc hn he k ((P.mem_support S j).mpr ht)
        exact ((P.mem_support S i).mp (heq ▸ h)) hs
      simp [hs,ht]
    have heq := P.same_support hm hc hn he h ((P.mem_support S i).mpr hs)
    have ht := (P.mem_support S j).mp (heq ▸ k)
    have hh := he S i j hs ht S
    rw [P.bon S i hs,P.bon S j ht] at hh
    linarith only [hh]
  let a := fun l => (Pi.single l (1-w l) : ι → ℝ)
  have hae : a i = a j := by
    apply P.injective hm
    funext S
    rw [show a i = Pi.single i (1-w i) from rfl,show a j = Pi.single j (1-w j) from rfl,
      mulVec_single,mulVec_single]
    exact equal S
  by_contra hij
  have hh := congrFun hae i
  simp [a,hij] at hh
  exact (sub_pos.mpr (hm.budget.lt i)).ne' hh

end Chart

end RA18.Weight.Excess
