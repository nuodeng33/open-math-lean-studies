module

public import StructureCompetition.PencilSelection.GateHistory

/-!
# A six-parameter loss budget and the degree ceiling

SEVEN-FLAG.md §1. At time n the next product costs at most 2n.
Consequently no proper subsequence of the seven products suffices.
Retain the number of old pivots below the target at the last step.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def gateHeight (D : Finset ℕ) : ℕ := D.sup id

def gateRoom (l : GateWord) (r : ℕ) : Prop :=
  44 ≤ gateHeight (gatePivots l) * 2^r ∧
    l.length^2 ≤ gateSpent l + l.length + 6

instance (l : GateWord) (r : ℕ) : Decidable (gateRoom l r) := by
  unfold gateRoom
  infer_instance

variable {l : GateWord} {V : Reg} {a b z r : ℕ} {D : Finset ℕ} {p : ℝ[X]}

theorem gate_zero (l : GateWord) : 0 ∈ gatePivots l := by
  induction l with
  | nil => exact Finset.mem_insert_self ..
  | cons x l ih =>
    obtain ⟨a,b,z⟩ := x
    exact Finset.mem_insert_of_mem ih

theorem GateHistory.low_count (h : GateHistory l V) (ha : a ∈ gatePivots l) (hp : 0 < a) :
    (lowInputs (gatePivots l) a).card ≤ l.length := by
  have hs : lowInputs (gatePivots l) a ⊆ ((gatePivots l).erase 0).erase a := by
    intro i hi
    obtain ⟨hi,hl,hr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨hr.ne,Finset.mem_erase.mpr ⟨hl.ne',hi⟩⟩
  have he := Finset.card_le_card hs
  rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.ne',ha⟩),
    Finset.card_erase_of_mem (gate_zero l),h.card] at he

theorem GateHistory.ceiling (h : GateHistory l V) (hm : Move (gatePivots l) a b z) :
    gatePrice (gatePivots l) a b z ≤ 2*l.length := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hm
  rw [two_mul]
  exact (min_le_left ..).trans
    (Nat.add_le_add (h.low_count h₁ (h₃.trans_le h₄)) (h.low_count h₂ h₃))

theorem GateHistory.spent_le (h : GateHistory l V) : gateSpent l+l.length ≤ l.length^2 := by
  induction h with
  | start => exact le_rfl
  | push prev _ _ _ _ _ hm _ ih =>
    have hc := prev.ceiling hm
    rw [gateSpent,List.length_cons,add_sq]
    omega

theorem Move.doubles (h : Move D a b z) : gateHeight (insert z D) ≤ gateHeight D * 2 := by
  have ha : a ≤ gateHeight D := Finset.le_sup (f := id) h.1
  have hb : b ≤ a := h.2.2.2.1
  have hz : z ≤ a+b := h.2.2.2.2.2.1
  rw [gateHeight,Finset.sup_insert]
  change max z (gateHeight D) ≤ gateHeight D * 2
  omega

theorem GateHistory.pre_room (h : GateHistory l V) (hm : Move (gatePivots l) a b z)
    (hr : gateRoom ((a,b,z)::l) r) : gateRoom l (r+1) := by
  obtain ⟨hd,hk⟩ := hr
  rw [gatePivots] at hd
  rw [gateSpent,List.length_cons,add_sq] at hk
  refine ⟨?_,by have := h.ceiling hm;omega⟩
  rw [pow_succ',← mul_assoc]
  exact hd.trans (Nat.mul_le_mul_right _ hm.doubles)

theorem GateHistory.length_seven (h : GateHistory l V) (hl : l.length ≤ 7)
    (hp : p ∈ V) (hd : p.natDegree = 44)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 45 => p.coeff i.val)) :
    l.length = 7 ∧ gateRoom l 0 := by
  obtain ⟨hz,hk⟩ := h.funded.end_test hp hd hi
  have hc := Finset.card_filter_le (gatePivots l) (fun i => i ≤ 44)
  rw [h.card] at hc
  have hs := h.spent_le
  have he : l.length = 7 := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show l.length ≤ 6 by omega) 2
    omega
  refine ⟨he,?_,?_⟩
  · rw [pow_zero,mul_one]
    exact Finset.le_sup (f := id) hz
  rw [he] at hc ⊢
  omega

end
end StructureCompetition.PencilSelection
