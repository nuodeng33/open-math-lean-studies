module

public import MatrixCertificates.MultiplicationDualEight
public import MatrixCertificates.MultiplicationDepthSafety
public import MatrixCertificates.MultiplicationFinalists

@[expose] public section

namespace MultiplicationBudget.Classify32
open MultiplicationBudget.Normal Polynomial Symbolic HighStrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem oct_small (i j : ℕ) (hi : i≤4) (hj : j≤4)
    (low : PivotCount.deg [0,1,2,4,8] ⟨i,j⟩≤8) :
    Branch octicBasis [0,1,2,4,8] 2 i j := by
  classical
  have three (k : Fin 3) := generic_budget 2 (DualEight.basis k) (by
    rw [DualEight.basis_length];decide +kernel)
  choose polys ne able using three
  refine ⟨∏k,polys k,Finset.prod_ne_zero_iff.mpr (fun k _=>ne k),?_⟩
  intro θ xs ys V p _ _ comp inc prog deg
  rw [spec_octic] at inc
  let c := θ 0
  let h := H (θ 0) (θ 1) (θ 2) (θ 3)
  let base := DualEight.base c
  let U := Normal.factor (h::base) i xs
  let T := Normal.factor (h::base) j ys
  change V ≤ spanList ((U*T)::h::base) at inc
  have alternatives : i=0 ∨ j=0 ∨ (i≤3 ∧ j≤3) := by
    have test : ∀ a b : Fin 5, PivotCount.deg [0,1,2,4,8] ⟨a.val,b.val⟩ ≤ 8 →
        a.val=0 ∨ b.val=0 ∨ (a.val≤3 ∧ b.val≤3) := by decide +kernel
    exact test ⟨i,by omega⟩ ⟨j,by omega⟩ low
  have cover : ∃ k : Fin 3, ∃ u : Fin 5→ℝ,
      spanList ((U*T)::h::base) ≤ spanList (spec u (DualEight.basis k)) := by
    rcases alternatives with e|e|⟨ie,je⟩
    · subst i
      apply DualEight.redundant (θ 0) (θ 1) (θ 2) (θ 3)
      have u1 : U=1 := by simp [U,Normal.factor]
      rw [u1,one_mul]
      exact factor_mem _ _ hj _
    · subst j
      apply DualEight.redundant (θ 0) (θ 1) (θ 2) (θ 3)
      have t1 : T=1 := by simp [T,Normal.factor]
      rw [t1,mul_one]
      exact factor_mem _ _ hi _
    · apply DualEight.cover (θ 0) (θ 1) (θ 2) (θ 3)
      · change Normal.factor (h::base) i xs ∈ spanList base
        rw [factor_tail _ _ (show i≤base.length from ie)]
        exact factor_mem _ _ ie _
      · change Normal.factor (h::base) j ys ∈ spanList base
        rw [factor_tail _ _ (show j≤base.length from je)]
        exact factor_mem _ _ je _
  obtain ⟨k,u,hv⟩ := cover
  have e := able k u _ p (inc.trans hv) prog
  right
  unfold recorded at e ⊢
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) e

private theorem after16 : Accounts stem16 [0,1,2,4,8,12,16] 1 := by
  apply gate_split
  intro i j ord hj
  change j≤6 at hj
  have hi := ord.trans hj
  by_cases hit : i=6 ∧ j=6
  · obtain ⟨rfl,rfl⟩ := hit
    exact raw_step (by decide) (by decide) (by decide) finalist16
  interval_cases j <;> interval_cases i <;> first
    | exact too_small (by decide) (by decide) (by decide)
    | omega

private theorem after20 : Accounts stem20 [0,1,2,4,8,12,20] 1 := by
  apply gate_split
  intro i j ord hj
  change j≤6 at hj
  have hi := ord.trans hj
  by_cases hit : i=5 ∧ j=6
  · obtain ⟨rfl,rfl⟩ := hit
    exact raw_step (by decide) (by decide) (by decide) finalist20
  interval_cases j <;> interval_cases i <;> first
    | exact too_small (by decide) (by decide) (by decide)
    | exact overshoots (by decide) (by decide) (by decide) (by decide)
    | omega

private theorem after24 : Accounts stem24 [0,1,2,4,8,12,24] 1 := by
  apply gate_split
  intro i j ord hj
  change j≤6 at hj
  have hi := ord.trans hj
  by_cases hit : i=4 ∧ j=6
  · obtain ⟨rfl,rfl⟩ := hit
    exact raw_step (by decide) (by decide) (by decide) finalist24
  interval_cases j <;> interval_cases i <;> first
    | exact too_small (by decide) (by decide) (by decide)
    | exact overshoots (by decide) (by decide) (by decide) (by decide)
    | omega

private theorem after12 : Accounts stem12 [0,1,2,4,8,12] 2 := by
  apply gate_split
  intro i j ord hj
  change j≤5 at hj
  have hi := ord.trans hj
  by_cases h16 : i=3 ∧ j=5
  · obtain ⟨rfl,rfl⟩ := h16
    exact raw_step (by decide) (by decide) (by decide) after16
  by_cases h20 : i=4 ∧ j=5
  · obtain ⟨rfl,rfl⟩ := h20
    exact raw_step (by decide) (by decide) (by decide) after20
  by_cases h24 : i=5 ∧ j=5
  · obtain ⟨rfl,rfl⟩ := h24
    exact raw_step (by decide) (by decide) (by decide) after24
  by_cases other : i=4 ∧ j=4
  · obtain ⟨rfl,rfl⟩ := other
    apply raw_step (by decide) (by decide) (by decide)
    exact depth_accounts _ _ [2,2,1,1,1,1] 1 (by decide +kernel) (depth_add (depth_add octic_depth))
  interval_cases j <;> interval_cases i <;> first
    | exact too_small (by decide) (by decide) (by decide)
    | omega

theorem octic_complete : Accounts octicBasis [0,1,2,4,8] 3 := by
  apply gate_split
  intro i j ord hj
  change j≤4 at hj
  have hi := ord.trans hj
  by_cases low : PivotCount.deg [0,1,2,4,8] ⟨i,j⟩≤8
  · exact oct_small _ _ hi hj low
  by_cases core : i=3 ∧ j=4
  · obtain ⟨rfl,rfl⟩ := core
    exact raw_step (by decide) (by decide) (by decide) after12
  by_cases p9 : i=1 ∧ j=4
  · obtain ⟨rfl,rfl⟩ := p9
    apply raw_step (by decide) (by decide) (by decide)
    exact depth_accounts _ _ [2,1,1,1,1] 2 (by decide +kernel) (depth_add octic_depth)
  by_cases p10 : i=2 ∧ j=4
  · obtain ⟨rfl,rfl⟩ := p10
    apply raw_step (by decide) (by decide) (by decide)
    exact depth_accounts _ _ [2,1,1,1,1] 2 (by decide +kernel) (depth_add octic_depth)
  by_cases p16 : i=4 ∧ j=4
  · obtain ⟨rfl,rfl⟩ := p16
    apply raw_step (by decide) (by decide) (by decide)
    exact depth_accounts _ _ [2,1,1,1,1] 2 (by decide +kernel) (depth_add octic_depth)
  interval_cases j <;> interval_cases i <;> first
    | exact False.elim (low (by decide))
    | omega

end
end MultiplicationBudget.Classify32
