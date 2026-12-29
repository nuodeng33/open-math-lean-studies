module

public import RankCompetition.TR05.JetTerminalRadial

/-!
The full lower triangle and every accessible difference along the other diagonals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
variable {z : Seed A B} {R : Submodule ℝ (Grid A B × Grid A B)} (h : PairMoves N z R)
include h

theorem PairMoves.main_list (s : ℕ) (hs : s < N) : (bandSum (mainCell z) s,0) ∈ R := by
  have ha (m : ℕ) (hm : m < N) : (bandSum (halfCell z) m,0) ∈ R := by
    induction m with
    | zero => simpa [bandSum,halfCell,upto_zero,convolution] using h.left 0 hm
    | succ m ih =>
      simpa only [Prod.mk_add_mk,add_zero,half_step] using R.add_mem (h.left _ hm) (ih (by omega))
  induction s with
  | zero => simpa [bandSum,mainCell,upto_zero,convolution] using h.left 0 hs
  | succ s ih =>
    simpa only [Prod.mk_add_mk,add_zero,main_step] using R.add_mem (ha _ hs) (ih (by omega))

theorem PairMoves.final_list (s : ℕ) (hs : s<N) : (0,bandSum (lastCell z) s) ∈ R := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 => simpa [bandSum,lastCell,rawCell,convolution] using h.right 0 hs
    | 1 => simpa [bandSum,lastCell,rawCell,convolution,sum_range_succ] using h.right 1 hs
    | s+2 =>
      rw [last_step]
      simpa only [Prod.mk_add_mk,add_zero] using
        R.add_mem (h.right _ hs) (ih s (by omega) (by omega))

theorem PairMoves.joined (s : ℕ) (hs : s<N) :
    bandSum (joint z) s ∈ R := by
  have he : bandSum (joint z) s = (bandSum (mainCell z) s,0) + (0,bandSum (lastCell z) s) := by
    apply Prod.ext <;> simp [bandSum,joint,Prod.fst_sum,Prod.snd_sum]
  rw [he]
  exact R.add_mem (h.main_list s hs) (h.final_list s hs)

theorem PairMoves.walk (i j q : ℕ) (hi : i+q<N) (hj : j+q<N) :
    joint z (i+q) j - joint z i (j+q) ∈ R := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    have h₀ := h.step (i+q+1) (j+1) hi (by omega)
    rw [staircase] at h₀
    have h₁ := R.add_mem h₀ (ih (j+1) (by omega) (by omega))
    rwa [sub_add_sub_cancel,show j+1+q=j+q.succ by omega] at h₁

theorem PairMoves.cell (i j : ℕ) (hs : i+j<N) : joint z i j ∈ R := by
  let s := i+j
  have h₁ (m : ℕ) (hm : m≤s) : joint z m (s-m) - joint z 0 s ∈ R := by
    have ht := h.walk 0 (s-m) m (by unfold s at *;omega) (by unfold s at *;omega)
    rwa [zero_add,Nat.sub_add_cancel hm] at ht
  have hv := R.sum_mem (t:=range (s+1)) (fun k hk => h₁ k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [sum_sub_distrib,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ] at hv
  have hw := (R.sub_mem_iff_right (h.joined s hs)).mp hv
  have hx := (R.smul_mem_iff (by positivity : ((s+1 : ℕ):ℝ) ≠ 0)).mp hw
  have ht := h₁ i (by unfold s;omega)
  rwa [show s-i=j by unfold s;omega, R.sub_mem_iff_left hx] at ht

end Terminal

end RankCompetition.TR05.Jet
