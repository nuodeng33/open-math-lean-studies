module

public import PairLaurent.Head

/-! PAIR-CHARTS. The two formal Laurent versions of (4), stated on the same true pair closures. -/
@[expose] public section
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open MeanPair PairPrefix

variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}

theorem joint_B (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔
    PowerSeries.coeff 5 (reverseAt 24 (D^2) * (reverseAt 20 G)⁻¹) = 0 ∧
    PairB.criterion (PairBReal.recover G D) := by
  rw [PairBReal.joint_iff hg hd,head_B,residue_B (centered hg) (centered hd)]

theorem joint_C (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔
    ∃! u : PS, Root24 P u ∧ PowerSeries.coeff 5 (u*(reverseAt 8 D)⁻¹) = 0 ∧
      PairC.criterion (PairCReal.recover P D) := by
  rw [PairCReal.joint_iff hp hd,head_C]
  constructor
  · rintro ⟨hc,hy⟩
    obtain ⟨u,hu,uniq⟩ := exists_root24 (centered hp)
    exact ⟨u,⟨hu,(residue_C (centered hp) (centered hd) hu).trans hc,hy⟩,fun v hv => uniq v hv.1⟩
  rintro ⟨u,⟨hu,hc,hy⟩,_⟩
  exact ⟨(residue_C (centered hp) (centered hd) hu).symm.trans hc,hy⟩

end
end MultiplicationBudget.PairLaurent
