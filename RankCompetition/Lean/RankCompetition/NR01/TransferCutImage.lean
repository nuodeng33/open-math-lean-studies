module

public import RankCompetition.NR01.TransferSweepPuncture
public import RankCompetition.NR01.OddEnlarged

/-! The rank left after reducing every partial product row
modulo the three-dimensional polygon space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ}

def evaluate (M : Fin n → Fin n → ℝ) : Functional n →ₗ[ℝ] (Fin n → ℝ) where
  toFun φ i := φ (M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rows (p : Pair n r) (B : Finset (Fin r)) :=
  Submodule.span ℝ (Set.range (partialRow p B))

def rowRank (p : Pair n r) (B : Finset (Fin r)) := finrank ℝ (rows p B)

def extra (p : Pair n r) (B : Finset (Fin r)) :=
  (hull n).dualAnnihilator.map (evaluate (partialRow p B))

def joint (p : Pair n r) (B : Finset (Fin r)) := rows p B ⊔ rows p Bᶜ

def shared (p : Pair n r) (B : Finset (Fin r)) := rows p B ⊓ rows p Bᶜ

lemma row_mem (p : Pair n r) (B : Finset (Fin r)) (i) :
    partialRow p B i ∈ rows p B := Submodule.subset_span ⟨i,rfl⟩

lemma ker_eval (p : Pair n r) (B : Finset (Fin r)) :
    (evaluate (partialRow p B)).ker = (rows p B).dualAnnihilator := by
  ext φ
  rw [LinearMap.mem_ker,(rows p B).mem_dualAnnihilator]
  constructor
  · intro he
    have hsub : rows p B ≤ φ.ker := by
      apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun he i)
    exact fun _ hx => LinearMap.mem_ker.mp (hsub hx)
  intro h
  exact funext fun i => h _ (row_mem p B i)

lemma hull_inside (p : Pair n r) (B : Finset (Fin r)) :
    hull n ≤ joint p B := by
  apply Submodule.span_le.mpr
  rintro y ⟨i,rfl⟩
  rw [← partial_add p B i]
  exact Submodule.add_mem_sup (row_mem p B i) (row_mem p Bᶜ i)

lemma joint_eq (p : Pair n r) (B : Finset (Fin r)) :
    hull n ⊔ rows p B = joint p B := by
  refine le_antisymm (sup_le (hull_inside p B) le_sup_left) (sup_le le_sup_right ?_)
  apply Submodule.span_le.mpr
  rintro y ⟨i,rfl⟩
  have he : partialRow p Bᶜ i = column i - partialRow p B i := by
    rw [← partial_add p B i,add_sub_cancel_left]
  rw [he]
  exact Submodule.add_mem_sup (column_mem i) ((rows p B).neg_mem (row_mem p B i))

lemma extra_dim (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n) :
    finrank ℝ (joint p B) = 3 + finrank ℝ (extra p B) := by
  have hh := dim_map (hull n).dualAnnihilator (evaluate (partialRow p B))
  rw [ker_eval,← Submodule.dualAnnihilator_sup_eq,joint_eq] at hh
  have hf := Subspace.finrank_add_finrank_dualAnnihilator_eq (hull n)
  have hg := Subspace.finrank_add_finrank_dualAnnihilator_eq (joint p B)
  rw [Gon.hull_dim hn] at hf
  unfold extra
  omega

theorem rank_formula (p : Pair n r) (B : Finset (Fin r)) (hn : 3 ≤ n) :
    rowRank p B + rowRank p Bᶜ =
      3 + finrank ℝ (extra p B) + finrank ℝ (shared p B) := by
  rw [← extra_dim p B hn]
  exact (Submodule.finrank_sup_add_finrank_inf_eq (rows p B) (rows p Bᶜ)).symm

end RankCompetition.NR01.Transfer.Cuts
