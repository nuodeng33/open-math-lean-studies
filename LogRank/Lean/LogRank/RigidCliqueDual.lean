module

public import LogRank.RigidSplitKernel

/-! The square relations of the columns control every off-diagonal
product in the transposed table. Only one coordinate per basis column
is needed for the remaining diagonal terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Matrix Module Layers.Split

variable {X Y : Type} {s : ℕ} {f : X → Y → Bool}

private def mixed (b : Y → Fin s → ℝ) : Matrix Y (Slot s) ℝ :=
  Matrix.of fun y => relation (b y)

private def squareCols (b : Y → Fin s → ℝ) : Matrix Y (Fin s) ℝ :=
  Matrix.of fun y i => b y i * b y i

private def joint (b : Y → Fin s → ℝ) : Submodule ℝ (Y → ℝ) :=
  LinearMap.range (mixed b).mulVecLin ⊔ LinearMap.range (squareCols b).mulVecLin

private theorem pair_mem (b : Y → Fin s → ℝ) (i j : Fin s) :
    (fun y => b y i * b y j) ∈ joint b := by
  by_cases he : i = j
  · subst j
    apply Submodule.mem_sup_right
    exact ⟨Pi.single i 1, mulVec_single_one (squareCols b) i⟩
  apply Submodule.mem_sup_left
  refine ⟨(2 : ℝ)⁻¹ • hit i j, ?_⟩
  rw [mulVecLin_apply, mulVec_smul]
  ext y
  have h := congrFun (slice_relation i (b y)) j
  change (relation (b y) ⬝ᵥ hit i j) / 2 = _ at h
  rw [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm he), sub_zero, smul_eq_mul] at h
  change (2 : ℝ)⁻¹ * (relation (b y) ⬝ᵥ hit i j) = _
  rw [mul_comm, ← div_eq_mul_inv]
  exact h

private theorem transpose_mem {v : Fin s → X → ℝ} {b : Y → Fin s → ℝ}
    (hb : ∀ y, synthesis v *ᵥ b y = (Paths.signed f).col y) :
    Halo.degree (Function.swap f) 2 ≤ joint b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  let p (i j : Fin s) : Y → ℝ := fun y => b y i * b y j
  have hh : (∑ i, ∑ j, (v i (w 0) * v j (w 1)) • p i j) ∈ joint b :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (pair_mem b i j)
  change (fun y => ∏ k : Fin 2, Paths.signed f (w k) y) ∈ joint b
  convert hh using 1
  ext y
  have hv (x : X) : Paths.signed f x y = ∑ i, b y i * v i x := by
    have h := congrFun (hb y).symm x
    simpa only [Matrix.col_apply, synth_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [Fin.prod_univ_two, hv, hv, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable [Fintype Y]

private theorem joint_bound {v : Fin s → X → ℝ} {b : Y → Fin s → ℝ}
    (hv : ∀ i, v i * v i = 1)
    (hc : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range (Paths.signed f).col))
    (hb : ∀ y, synthesis v *ᵥ b y = (Paths.signed f).col y) :
    finrank ℝ (Halo.degree f 2) + finrank ℝ (Halo.degree (Function.swap f) 2) ≤
      1 + s.choose 2 + s := by
  have hm : Submodule.span ℝ (Set.range (mixed b)ᵀ.col) ≤
      LinearMap.ker (realize v).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    apply relation_ker hv (b := b y)
    rw [hb]
    ext x
    exact (sq (Paths.signed f x y)).symm.trans (Angle.sign_square f x y)
  have hA := Submodule.finrank_mono hm
  rw [Matrix.finrank_span_range_col, Matrix.rank_transpose,
    ← Matrix.finrank_range_mulVecLin] at hA
  have hB := (squareCols b).rank_le_card_width
  rw [Fintype.card_fin, ← Matrix.finrank_range_mulVecLin] at hB
  have hC := Submodule.finrank_mono (products_le_range hv hc)
  have hD := Submodule.finrank_mono (transpose_mem hb)
  unfold joint at hD
  have hR := (realize v).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, slot_count] at hR
  have hS := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (mixed b).mulVecLin) (LinearMap.range (squareCols b).mulVecLin)
  omega

theorem quadratic_sum (f : X → Y → Bool) :
    finrank ℝ (Halo.degree f 2) + finrank ℝ (Halo.degree (Function.swap f) 2) ≤
      ((Paths.signed f).rank + 1).choose 2 + 1 := by
  obtain ⟨c, _, hc⟩ := code_columns (Paths.signed f)
  let v := (Paths.signed f).col ∘ c
  have hv (i) : v i * v i = 1 := by
    ext x
    exact (sq (Paths.signed f x (c i))).symm.trans (Angle.sign_square f x (c i))
  have h (y : Y) : ∃ a, synthesis v *ᵥ a = (Paths.signed f).col y := by
    have hy : (Paths.signed f).col y ∈ Submodule.span ℝ (Set.range v) := by
      unfold v
      rw [hc]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    exact ⟨a, (synth_sum v a).trans ha⟩
  choose b hb using h
  apply (joint_bound hv hc hb).trans
  rw [Nat.choose_succ_succ _ 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
  omega

theorem transpose_width (f : X → Y → Bool) :
    finrank ℝ (Halo.degree (Function.swap f) 2) ≤
      (Paths.signed f).rank + deficiency f := by
  have h := quadratic_sum f
  rw [Nat.choose_succ_succ _ 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl] at h
  unfold deficiency
  omega

end LogRank.Rigid
