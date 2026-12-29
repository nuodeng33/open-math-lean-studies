module

public import LogRank.SlotDualTable
public import LogRank.SlotMenuUpper
public import LogRank.SlotMenuJoin

/-! A single uncovered query works for every response, including closure limits and tolerances chosen afterwards. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StructureCompetition SlotMove
variable {D T : Type} {s t ε Γ : ℝ} {j : ℕ}

open SlotDual SlotMix
abbrev Table (n : ℕ) := localWord n → localWord n → ℝ
abbrev Members (n k : ℕ) := Policy (localWord n) (localWord n) k
def target (n : ℕ) := goals (Paths.signed (SlotLetters.H (4*n))) (slots n)
def cost (n k : ℕ) (t : ℝ) (j : ℕ) :=
  W (fun z : Members n k => attainable t z) (target n) j

theorem compact (n : ℕ) : IsCompact (target n) :=
  (Set.finite_range _).isCompact

theorem inhabited (n : ℕ) : (target n).Nonempty :=
  ⟨_,⟨(⟨0,slots_pos n⟩,⟨0,slots_pos n⟩),rfl⟩⟩

theorem available (ht : 0 ≤ t) (z : Policy X Y k) : (attainable t z).Nonempty := by
  refine ⟨0,Unit,inferInstance,fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · simp [dotProduct,ht]
  · simp [dotProduct,ht]
  simp [dotProduct]

theorem contained {z : Policy X Y k} {F : X → Y → ℝ} [Fintype X] [Fintype Y]
    (hf : F ∈ attainable t z) : strategyErr (attainable t) z F ≤ 0 := by
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem (x := F) hf).trans_eq (dist_self _)

theorem coordinate {F G : X → Y → ℝ} [Fintype X] [Fintype Y] (x : X) (y : Y) :
    |F x y - G x y| ≤ dist F G := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ y).trans (dist_le_pi_dist _ _ x)

theorem simultaneous (hn : 16 ≤ n) (hk : j*k ≤ letters n)
    (C : Finset (Members n k)) (hc : C.card ≤ j) :
    ∃ F ∈ target n, ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t →
      3/4 - t/(2*(letters n:ℝ)) ≤ strategyErr (attainable t) z F := by
  obtain ⟨U,hU⟩ := SlotMenu.join C hc
  let p := fun x : SlotMix.Domain n => x.2
  let P := U.P.submatrix p id
  let Q := U.Q.submatrix p id
  obtain ⟨i,y,h⟩ := all_responses hn hk (P := P) (Q := Q) (fun x => U.unitP x.2)
    (fun x => U.unitQ x.2) ((rank_submatrix_le _ _ _).trans U.boundP)
    ((rank_submatrix_le _ _ _).trans U.boundQ)
  let F := query (Paths.signed (SlotLetters.H (4*n))) i y
  refine ⟨F,⟨(i,y),rfl⟩,?_⟩
  intro z hz t ht
  rw [strategyErr_eq_infDist_S]
  apply (Metric.le_infDist (available ht z)).mpr
  intro G hG
  have hu : Lift G U.P U.Q t := hU z hz t hG
  have he := h G t (dist F G) ht hu dist_nonneg (fun x y => coordinate x y)
  have hpos : 0 < (letters n:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le n).trans_lt (large n))
  rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]
  exact he

end LogRank.SlotMenu
