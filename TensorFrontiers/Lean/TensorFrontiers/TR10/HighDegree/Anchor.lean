module

public import TensorFrontiers.TR10.HighDegree.Projection

/-! A decomposable point survives in the limit of CP spans and supplies a reference hyperplane. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n} {F : Frame T r}

def Separated (m : Family d n r) (a : Space r) (i : Fin d) : Prop :=
  ∀ (w z : Config d n) (u v : Space n),
    (a ⬝ᵥ m (Function.update w i u)) * (a ⬝ᵥ m (Function.update z i v)) =
      (a ⬝ᵥ m (Function.update w i v)) * (a ⬝ᵥ m (Function.update z i u))

theorem factor_value (A : Factors d n r) (i : Fin d)
    (j : Fin r) (u : Space n) (w : Config d n) :
    packet (columns A) (Function.update w i u) j = (A j i ⬝ᵥ u) *
      ∏ k ∈ univ.erase i, A j k ⬝ᵥ w k := by
  rw [columns_apply, ← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

namespace Frame
variable (F : Frame T r)

def normalizedRow (j : Fin r) (s : ℕ) : Space r :=
  ((‖(F.B s).row j‖ : ℂ)⁻¹) • (F.B s).row j

theorem row_eq (j : Fin r) (s : ℕ) (w : Config d n) :
    F.normalizedRow j s ⬝ᵥ F.seq s w =
      ((‖(F.B s).row j‖ : ℂ)⁻¹) * packet (columns (F.A s)) w j := by
  rw [normalizedRow, smul_dotProduct, smul_eq_mul, ← F.seq_original]
  rfl

theorem row_scale (j : Fin r) (s : ℕ) : ‖F.normalizedRow j s‖ = 1 := by
  have h : (F.B s).row j ≠ 0 := by
    intro he
    exact F.regular s (Matrix.det_eq_zero_of_row_eq_zero j fun k => congrFun he k)
  rw [normalizedRow, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem row_sep (j : Fin r) (s : ℕ) (i : Fin d) :
    Separated (F.seq s) (F.normalizedRow j s) i := by
  intro w z u v
  simp only [F.row_eq, factor_value]
  ac_rfl

theorem separated (j : Fin r) (i : Fin d) :
    ∃ a : Space r, a ≠ 0 ∧ Separated F.m a i := by
  have hb (s : ℕ) : F.normalizedRow j s ∈ Metric.closedBall (0 : Space r) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, F.row_scale]
  obtain ⟨a, _, σ, hσ, ha⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hn : ‖a‖ = 1 := by
    refine tendsto_nhds_unique ha.norm ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun t => (F.row_scale j (σ t)).symm)
  have hl (w : Config d n) : Tendsto
      (fun s => F.normalizedRow j (σ s) ⬝ᵥ F.seq (σ s) w) atTop (𝓝 (a ⬝ᵥ F.m w)) := by
    have hc : Continuous fun z : Space r × Space r => z.1 ⬝ᵥ z.2 :=
      continuous_fst.dotProduct continuous_snd
    exact (hc.tendsto _).comp (ha.prodMk_nhds ((F.lim w).comp hσ.tendsto_atTop))
  refine ⟨a, fun he => by simp [he] at hn, ?_⟩
  intro w z u v
  apply tendsto_nhds_unique ((hl _).mul (hl _))
  refine ((hl _).mul (hl _)).congr' ?_
  exact Eventually.of_forall fun s => (F.row_sep j (σ s) i w z u v).symm

end Frame

/-- A nonzero linear functional on the limiting frame that separates the
chosen slot from all the others. -/
structure Anchor (F : Frame T r) (i : Fin d) where
  a : Space r
  z : Config d n
  p : Space n
  split : Separated F.m a i
  nz : a ⬝ᵥ F.m (Function.update z i p) ≠ 0

theorem anchor_exists (F : Frame T r) (j : Fin r) (i : Fin d) :
    Nonempty (Anchor F i) := by
  obtain ⟨a, ha, hs⟩ := F.separated j i
  obtain ⟨l, hl⟩ := Function.ne_iff.mp ha
  let z := basisWord (F.c l)
  refine ⟨⟨a, z, z i, hs, ?_⟩⟩
  rw [Function.update_eq_self]
  change a ⬝ᵥ packet F.E (basisWord (F.c l)) ≠ 0
  rw [packet_basis, F.basis l, dotProduct_single_one]
  exact hl

namespace Anchor

variable {i : Fin d} (U : Anchor F i)

def alpha (u : Space n) : ℂ :=
  (U.a ⬝ᵥ F.m (Function.update U.z i u)) / (U.a ⬝ᵥ F.m (Function.update U.z i U.p))

def perp (u : Space n) : Space n := u - U.alpha u • U.p

theorem perp_eq (w : Config d n) (u : Space n) :
    U.a ⬝ᵥ F.m (Function.update w i (U.perp u)) = 0 := by
  have he := U.split w U.z u U.p
  change U.a ⬝ᵥ F.m.toLinearMap w i (u - U.alpha u • U.p) = 0
  rw [map_sub, map_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_eq_zero, MultilinearMap.toLinearMap_apply, MultilinearMap.toLinearMap_apply,
    alpha, div_mul_eq_mul_div, eq_div_iff U.nz, he, mul_comm]

end Anchor

end TensorFrontiers.TR10.HighDegree
