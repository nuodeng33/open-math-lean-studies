import ParityChartFrozenTube
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! # Physical determinant of the zero-amplitude frozen-mask derivative. -/
noncomputable section
set_option maxRecDepth 2048
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def idx4 : Fin 4 ≃ (Fin 1 × Fin 4) := (Equiv.uniqueProd (Fin 4) (Fin 1)).symm

def unit4 (i : Fin 4) : State := (coords 1).symm (EuclideanSpace.single (idx4 i) 1)

theorem unit4_zero (i : Fin 4) : unit4 i 0 =
    ((if 0 = i then 1 else 0), (if 1 = i then 1 else 0),
      (if 2 = i then 1 else 0), (if 3 = i then 1 else 0)) := by
  fin_cases i <;> simp [unit4,idx4,coords,EuclideanSpace.single_apply]

theorem unit4_amp (i : Fin 4) : a (unit4 i) = if 0 = i then 1 else 0 := by
  unfold a
  rw [unit4_zero]

theorem unit4_hidden_zero : u (unit4 0) = 0 := by
  unfold u
  rw [unit4_zero]
  norm_num <;> decide

def entry4 (η : ℝ) (M : Finset Site) (S : State) (i j : Fin 4) : ℝ :=
  ⟪coords 1 (Frozen.D η M S (unit4 j)),coords 1 (unit4 i)⟫

theorem entry4_formula {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (i j : Fin 4) :
    entry4 η M S i j = (if i = j then 1 else 0) +
      ∑ k : Site, if k ∈ M then η * weight eps k * (label k *
        (a (unit4 j) * g (u (unit4 i)) k + a (unit4 i) * g (u (unit4 j)) k) / 2 -
          g (u S) k ^ 2 * a (unit4 i) * a (unit4 j) / 4)
        else 0 := by
  unfold entry4
  rw [Frozen.D_eq,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,map_add,map_sum,inner_add_left,sum_inner]
  apply congrArg₂ (·+·)
  · rw [coords_inner,Fin.sum_univ_one,unit4_zero,unit4_zero]
    fin_cases i <;> fin_cases j <;> norm_num [dotRow,Fin.ext_iff]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Frozen.form η M ha]
    by_cases h : k ∈ M
    · simp only [h,if_true];ring
    · simp only [h,if_false]

theorem entry4_symm {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (i j : Fin 4) : entry4 η M S i j = entry4 η M S j i := by
  rw [entry4_formula ha,entry4_formula ha]
  apply congrArg₂ (·+·)
  · by_cases h : i = j
    · subst j; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∈ M
    · simp only [h,if_true];ring
    · simp only [h,if_false]

theorem entry4_amp_amp {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (hmask : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2) :
    entry4 η M S 0 0 = -(limitQ η (u S)-1) := by
  rw [entry4_formula ha,if_pos rfl,unit4_amp,if_pos rfl,unit4_hidden_zero]
  have hf (i : Site) : g (0:Hidden) i = 0 := by unfold g gate; norm_num
  have he (k : Site) : (if k ∈ M then η * weight eps k * (label k * (1 * g 0 k + 1 * g 0 k) / 2 -
        g (u S) k ^ 2 * 1 * 1 / 4) else 0) =
      (-(η/4)) * (weight eps k * (max (g (u S) k) 0)^2) := by
    rw [←hmask]
    by_cases hk : k ∈ M
    · simp only [hk,if_true,hf];ring
    · simp only [hk,if_false,mul_zero]
  simp_rw [he,←Finset.mul_sum,limitQ]
  ring

theorem entry4_hidden_hidden {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (i j : Fin 3) : entry4 η M S i.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [entry4_formula ha]
  simp [unit4_amp, Ne.symm (Fin.succ_ne_zero _), Matrix.one_apply, Fin.succ_inj]

def upper4 (η : ℝ) (M : Finset Site) (S : State) (i : Fin 3) := entry4 η M S 0 i.succ

def block4 (q : ℝ) (b : Fin 3 → ℝ) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (fun _ _ => -q) (fun _ j => b j) (fun i _ => b i) 1

theorem block4_det (q : ℝ) (b : Fin 3 → ℝ) :
    (block4 q b).det = -q - ∑ j, b j ^ 2 := by
  rw [block4,Matrix.det_fromBlocks_one₂₂,Matrix.det_unique]
  simp only [Matrix.sub_apply,Matrix.mul_apply,pow_two]

theorem entry4_reindex {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (hmask : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2) :
    Matrix.reindex (finSumFinEquiv (m:=1) (n:=3)).symm finSumFinEquiv.symm (entry4 η M S) =
      block4 (limitQ η (u S)-1) (upper4 η M S) := by
  have he (j : Fin 3) : finSumFinEquiv (m:=1) (n:=3) (Sum.inr j) = j.succ := by
    apply Fin.ext
    rw [finSumFinEquiv_apply_right]
    change 1+j.val = j.val+1
    omega
  ext i j
  cases i with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim ..; subst i
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim ..; subst j
      exact entry4_amp_amp ha hmask
    | inr j =>
      change entry4 η M S 0 (finSumFinEquiv (m:=1) (n:=3) (Sum.inr j)) = upper4 η M S j
      rw [he];rfl
  | inr i =>
    cases j with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim ..; subst j
      change entry4 η M S (finSumFinEquiv (m:=1) (n:=3) (Sum.inr i)) 0 = upper4 η M S i
      rw [he]
      exact entry4_symm ha _ _
    | inr j =>
      change entry4 η M S (finSumFinEquiv (m:=1) (n:=3) (Sum.inr i)) (finSumFinEquiv (m:=1) (n:=3) (Sum.inr j)) = _
      rw [he,he]
      exact entry4_hidden_hidden ha i j

theorem entry4_det {η : ℝ} {M : Finset Site} {S : State} (ha : a S = 0)
    (hmask : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2) :
    Matrix.det (entry4 η M S : Matrix (Fin 4) (Fin 4) ℝ) =
      -(limitQ η (u S)-1) - ∑ j, upper4 η M S j ^ 2 := by
  rw [←Matrix.det_reindex_self (finSumFinEquiv (m:=1) (n:=3)).symm,
    entry4_reindex ha hmask,block4_det]

#print axioms entry4_det


end MAIS.CoinLine.ParityChart
