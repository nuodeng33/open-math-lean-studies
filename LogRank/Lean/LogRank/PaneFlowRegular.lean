module

public import LogRank.PaneFlowPower
public import LogRank.CrossProbe
public import LogRank.JetRankRules

/-! A single regular sublist controls either input and every fixed contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {K e : ℕ} {U T : Finset Y} {v : Y → H → ℝ} {w : Y → L → ℝ}

def Steady (K : ℕ) (T : Finset Y) (v : Y → H → ℝ) : Prop :=
  Regular ((K:ℝ)^160000) (fun i => (1/2:ℝ) • v i) T

omit [Fintype H] [Fintype L] in
def joint (v : Y → H → ℝ) (w : Y → L → ℝ) (i : Y) : H ⊕ L → ℝ :=
  (1/2 : ℝ) • Sum.elim (v i) (w i)

theorem joint_short (hv : ∀ i, v i ⬝ᵥ v i ≤ 1) (hw : ∀ i, w i ⬝ᵥ w i ≤ 1)
    (i : Y) : joint v w i ⬝ᵥ joint v w i ≤ 1 := by
  rw [joint,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct,Fintype.sum_sum_type]
  have h := hv i
  have g := hw i
  simp only [Sum.elim_inl,Sum.elim_inr]
  unfold dotProduct at h g
  linarith only [h,g]

theorem joint_steady (h : Regular ((K:ℝ)^160000) (joint v w) U) :
    Steady K U v ∧ Steady K U w := by
  let P : Matrix H (H ⊕ L) ℝ := Matrix.fromCols 1 0
  let R : Matrix L (H ⊕ L) ℝ := Matrix.fromCols 0 1
  have hp (u : H ⊕ L → ℝ) : P *ᵥ u = fun j => u (.inl j) := by
    funext j
    simp [P,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  have hr (u : H ⊕ L → ℝ) : R *ᵥ u = fun j => u (.inr j) := by
    funext j
    simp [R,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  have hp' : Contractive P := by
    intro u
    rw [test,hp,dotProduct,dotProduct,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Angle.nn (fun j => u (.inr j)))
  have hr' : Contractive R := by
    intro u
    rw [test,hr,dotProduct,dotProduct,Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Angle.nn (fun j => u (.inl j)))
  exact ⟨rank_regular_image h hp' (fun i => by rw [hp]; rfl),
    rank_regular_image h hr' (fun i => by rw [hr]; rfl)⟩

theorem list_bound (u : Y → H → ℝ) : listRank u ≤ Fintype.card H := by
  simpa only [Matrix.one_mulVec] using listRank_generated (1 : Matrix H H ℝ) u

theorem prepare_pair (hK : 2^256 ≤ K) (he : e^8 ≤ K)
    (hh : Fintype.card H ≤ K^e) (hl : Fintype.card L ≤ K^e)
    (ht : T.Nonempty) (hv : ∀ i, v i ⬝ᵥ v i ≤ 1) (hw : ∀ i, w i ⬝ᵥ w i ≤ 1) :
    ∃ U ⊆ T, T.card * exp (-(K:ℝ)^162000) ≤ (U.card:ℝ) ∧
      Steady K U v ∧ Steady K U w := by
  have hk := big hK
  have hp : 1 < (K:ℝ)^160000 := lt_of_lt_of_le (by norm_num)
    (gap_one hk (by decide : 0 < 160000))
  obtain ⟨U,hu,hc,hr⟩ := rank_regular hp ht (joint_short hv hw) (list_bound (joint v w))
  have hd : (Fintype.card (H ⊕ L):ℝ) ≤ 2*(K:ℝ)^e := by
    rw [Fintype.card_sum]
    exact_mod_cast (show Fintype.card H + Fintype.card L ≤ 2*K^e by omega)
  have ha := hc.trans (sum_charge hk (by exact_mod_cast e_le he : (e:ℝ) ≤ K)
    (Nat.cast_nonneg _) hd)
  have hb := (Real.log_le_iff_le_exp (div_pos (card_real ht) (card_real hr.1))).mp ha
  refine ⟨U,hu,?_,joint_steady hr⟩
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (U.card:ℝ)]
  exact (div_le_iff₀ (card_real hr.1)).mp hb

end LogRank.PaneFlow
