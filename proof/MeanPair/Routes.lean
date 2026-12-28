module

public import MeanPair.LastGate

/-! MEAN-PAIR. Each prescribed residue locus equals the corresponding actual closure on the full centered slice. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

theorem first_leaf (hm : Centered 16 M) (hd : Centered 12 D) :
    point M D ∈ leaf 12 4 ↔ resR M D = 0 := by
  refine ⟨fun h => ?_,fun h => locus_leaf _ _ (first_attained hm hd h)⟩
  have hx := point_regular hm.toTop hd.toTop
  rw [←(point_rows hm.toTop hd.toTop).1]
  exact require_on_closure (fun _ => first_required) hx h
    (regular_rows hx).1.continuousAt

theorem second_leaf (hm : Centered 16 M) (hd : Centered 12 D) :
    point M D ∈ leaf 8 8 ↔ resB M = 0 ∧ resC M D = 0 := by
  refine ⟨fun h => ?_,fun h => locus_leaf _ _ (second_attained hm hd h)⟩
  have hx := point_regular hm.toTop hd.toTop
  obtain ⟨_,hb,hc⟩ := point_rows hm.toTop hd.toTop
  rw [←hb,←hc]
  exact ⟨require_on_closure (fun _ h h' => (second_required h h').1) hx h
      (regular_rows hx).2.1.continuousAt,
    require_on_closure (fun _ h h' => (second_required h h').2) hx h
      (regular_rows hx).2.2.continuousAt⟩

theorem first_route (hm : Centered 16 M) (hd : Centered 12 D) :
    point M D ∈ locus 12 4 ↔ resR M D = 0 :=
  ⟨fun h => (first_leaf hm hd).mp (locus_leaf _ _ h),first_attained hm hd⟩

theorem second_route (hm : Centered 16 M) (hd : Centered 12 D) :
    point M D ∈ locus 8 8 ↔ resB M = 0 ∧ resC M D = 0 :=
  ⟨fun h => (second_leaf hm hd).mp (locus_leaf _ _ h),second_attained hm hd⟩

end
end MultiplicationBudget.MeanPair
