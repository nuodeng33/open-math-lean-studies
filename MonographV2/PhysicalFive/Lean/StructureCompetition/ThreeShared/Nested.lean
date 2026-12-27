module

public import StructureCompetition.ThreeShared.Prescribed
public import StructureCompetition.PencilSelection.Sixth

/-! The full shared-cost obstruction and the nested examples for every budget from six on. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

theorem no_flag {S : Reg} (h : Admissible S) (k : ℕ) :
    ¬ Nonempty (MovingFlag (6+k) S) := by
  rintro ⟨f⟩
  let D : Aligned k S := ⟨f,h⟩
  obtain ⟨ha,hg⟩ := D.prescribed
  exact sixth_impossible D.normal (Eventually.of_forall (D.next 4 (by omega)))
    (Eventually.of_forall (D.next 5 (by omega))) ha hg

theorem finite_flag : CommonCosts 6 W ∧ CommonCosts 7 K ∧ CommonCosts 8 J :=
  ⟨common_of_no_flag W_rank (no_flag (tower_admissible 0) 0) ⟨_,seven,base_seven⟩,
    common_of_no_flag K_rank (no_flag K_admissible 1) K_upper,
    common_of_no_flag J_rank (no_flag J_admissible 2) J_upper⟩

theorem shared_costs {m : ℕ} (hm : 6 ≤ m) : CommonCosts m (targets m) := by
  apply tower_no_flag hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [targets,Nat.add_sub_cancel_left] using no_flag (tower_admissible k) k

/-- The unit-sphere lower bound holds concurrently for every positive finite
list length. The lower bound may depend on the length and on the norm. -/
theorem strict_error {m d j : ℕ} (hm : 6 ≤ m) (hd : 2^m ≤ d)
    (N : RealNorm (Window d)) (hj : 0 < j) :
    adaptive (space d (targets m)) (family d m) = 0 ∧
    0 < normWidth N (space d (targets m)) (family d m) j ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Fin j → Reg, (∀ i, Program initial m (S i)) →
      ∃ p ∈ targets m, N (pack d p) = 1 ∧
        ∀ i, ∀ q ∈ S i, ε < N (pack d p - pack d q) := by
  have hb : bounded (targets m) d := by
    intro p hp
    obtain ⟨S,hS,_,g⟩ := individual hm p hp
    exact (program_degree hS _ g).trans hd
  have h := shared_costs hm
  refine ⟨?_,h.positive d hd hb N j hj,h.uniform hd hb N hj⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [targets,Nat.add_sub_cancel_left] using adaptive_exact d k

/-- THREE-SHARED §5. All hypotheses concern the budget. The spaces and
their dimensions, simultaneous costs and per-target programs are explicit. -/
theorem nested (m : ℕ) (hm : 6 ≤ m) :
    finrank ℝ (targets m) = m+2 ∧
    (∀ p ∈ targets m, ∃ S, Program initial m S ∧ p ∈ S) ∧
    IsLeast {r | Shared (targets m) r} (m+1) ∧
    IsLeast {r | SharedClosure (targets m) r} (m+1) ∧
    MenuGap m (targets m) := by
  have h := shared_costs hm
  refine ⟨h.dim,?_,h.exact,h.closure,h.positive⟩
  intro p hp
  obtain ⟨S,hS,_,g⟩ := individual hm p hp
  exact ⟨S,hS,g⟩

end

end StructureCompetition.ThreeShared
