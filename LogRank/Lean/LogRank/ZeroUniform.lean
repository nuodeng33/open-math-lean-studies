module

public import LogRank.ZeroWeight
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A quantitative all-zero rectangle in terms of ordinary rank and
support size, and an exact agreement rectangle for a sparse edit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ZeroBlock

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {θ δ : ℝ} {r b : ℕ}

def mass (X : Type) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹

omit [Nonempty X] in
theorem mass_nonneg (X : Type) [Fintype X] : 0 ≤ mass X :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem mass_sum (X : Type) [Fintype X] [Nonempty X] :
    ∑ _x : X, mass X = 1 := by
  rw [sum_const,nsmul_eq_mul,card_univ,mass,mul_inv_cancel₀]
  positivity

omit [Nonempty X] [Nonempty Y] in
theorem support_count (E : Matrix X Y ℝ) :
    (∑ y, mass Y * supportCost E (fun _ => mass X) y) = (nnz E:ℝ)*mass X*mass Y := by
  classical
  rw [Sparse.nnz_cols,← mul_sum,Nat.cast_sum,sum_mul,sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_comm (mass Y)]
  congr 1
  unfold supportCost Sparse.colSupport
  rw [card_filter,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases he : E x y = 0 <;> simp [he]

theorem uniform (E : Matrix X Y ℝ) (ht : θ < 1)
    (hd : (nnz E:ℝ) ≤ δ*Fintype.card X*Fintype.card Y) (hδ : δ ≤ 1-θ) :
    ∃ (U : Finset X) (V : Finset Y), θ*Fintype.card X ≤ (U.card:ℝ) ∧
      (1-δ/(1-θ))^E.rank*Fintype.card Y ≤ (V.card:ℝ) ∧
      ∀ i ∈ U, ∀ j ∈ V, E i j = 0 := by
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hy : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  obtain ⟨U,V,hu,hv,he⟩ := of_density E (fun _ => mass X) (fun _ => mass Y)
    (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (mass_sum _) (mass_sum _) ht
    (by
      rw [support_count,mass,mass,← div_eq_mul_inv,← div_eq_mul_inv,
        div_le_iff₀ hy,div_le_iff₀ hx,mul_right_comm]
      exact hd) hδ
  rw [sum_const,nsmul_eq_mul,mass,← div_eq_mul_inv,le_div_iff₀ hx] at hu
  rw [sum_const,nsmul_eq_mul,mass,← div_eq_mul_inv,le_div_iff₀ hy] at hv
  exact ⟨U,V,hu,hv,he⟩

theorem half (E : Matrix X Y ℝ) (hd : (nnz E:ℝ) ≤ δ*Fintype.card X*Fintype.card Y)
    (hδ : 2*δ ≤ 1) :
    ∃ (U : Finset X) (V : Finset Y), Fintype.card X ≤ 2*U.card ∧
      (1-2*δ)^E.rank*Fintype.card Y ≤ (V.card:ℝ) ∧
      ∀ i ∈ U, ∀ j ∈ V, E i j = 0 := by
  obtain ⟨U,V,ha,hb,hz⟩ := uniform E (by norm_num : (1:ℝ)/2 < 1) hd (by linarith)
  rw [show δ/(1-1/2) = 2*δ by ring] at hb
  have hc : (Fintype.card X:ℝ) ≤ 2*U.card := by linarith
  exact ⟨U,V,by exact_mod_cast hc,hb,hz⟩

private theorem eighth_aux (hδ : 0 ≤ δ) (hd : 4*δ ≤ 1) :
    Real.exp (2*δ*(-Real.log 2)) ≤ 1-δ/(1-1/8) := by
  have he : Real.exp (-Real.log 2 / 2) ≤ 5/7 := by
    have hh : Real.exp (-Real.log 2 / 2) ^ 2 = 1/2 := by
      rw [pow_two,← Real.exp_add,add_halves,Real.exp_neg,
        Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]
    nlinarith
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-Real.log 2 / 2))
    (show 0 ≤ 1-4*δ by linarith) (show 0 ≤ 4*δ by positivity) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
  rw [show 4*δ*(-Real.log 2 / 2) = 2*δ*(-Real.log 2) by ring] at hc
  refine hc.trans ?_
  calc
    _ ≤ (1-4*δ) + 4*δ*(5/7) := add_le_add_right (mul_le_mul_of_nonneg_left he
      (by positivity)) _
    _ = _ := by ring

theorem eighth_cost {t : ℕ} (hδ : 0 ≤ δ) (hd : 4*δ ≤ 1)
    (hb : (t:ℝ)*δ ≤ 2*b) :
    (1:ℝ) ≤ 2^(4*b)*(1-δ/(1-1/8))^t := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    _ = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (((4*b:ℕ):ℝ)*Real.log 2+(t:ℝ)*(2*δ*(-Real.log 2))) := by
      apply Real.exp_monotone
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hl]
    _ = 2^(4*b)*Real.exp (2*δ*(-Real.log 2))^t := by
      rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul,
        Real.exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (eighth_aux hδ hd) t) (by positivity)

/-- Exact agreement. Both matrices, and every value in their
difference, may have arbitrary sign and magnitude. -/
theorem agreement (M L : Matrix X Y ℝ) (hr : 0 < r) (hb : 4*b ≤ r)
    (hm : M.rank ≤ r) (hl : L.rank ≤ r)
    (he : r*nnz (M-L) ≤ b*(Fintype.card X*Fintype.card Y)) :
    ∃ (U : Finset X) (V : Finset Y), Fintype.card X ≤ 2^(4*b)*U.card ∧
      Fintype.card Y ≤ 2^(4*b)*V.card ∧ ∀ i ∈ U, ∀ j ∈ V, M i j = L i j := by
  classical
  by_cases hz : b = 0
  · have hh : nnz (M-L) = 0 := by
      have h := Nat.le_of_mul_le_mul_left (show r*nnz (M-L) ≤ r*0 by
        simpa [hz] using he) hr
      exact Nat.eq_zero_of_le_zero h
    refine ⟨univ,univ,by simp [hz],by simp [hz],?_⟩
    intro i _ j _
    by_contra hne
    have hp : 0 < nnz (M-L) :=
      card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mpr hne⟩⟩
    omega
  let δ := (b:ℝ)/r
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hd : 4*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact_mod_cast hb
  have hs : (nnz (M-L):ℝ) ≤ δ*Fintype.card X*Fintype.card Y := by
    unfold δ
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (r:ℝ),
      mul_assoc (b:ℝ)]
    exact_mod_cast he
  obtain ⟨U,V,hu,hv,hzero⟩ := uniform (M-L) (by norm_num : (1:ℝ)/8 < 1) hs (by linarith)
  have hrr : (M-L).rank ≤ 2*r := (rank_sub M L).trans (by omega)
  have hc : ((M-L).rank:ℝ)*δ ≤ 2*b := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_right_comm 2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrr) (by positivity)
  have he' : (Fintype.card Y:ℝ) ≤ 2^(4*b)*V.card := by
    calc
      _ = (1:ℝ)*Fintype.card Y := (one_mul _).symm
      _ ≤ 2^(4*b)*(1-δ/(1-1/8))^(M-L).rank*Fintype.card Y :=
        mul_le_mul_of_nonneg_right (eighth_cost hδ hd hc) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hx : (Fintype.card X:ℝ) ≤ 8*U.card := by linarith
  have hh : 8 ≤ 2^(4*b) := (show 8 = 2^3 by decide).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  exact ⟨U,V,(show Fintype.card X ≤ 8*U.card by exact_mod_cast hx).trans
    (Nat.mul_le_mul_right _ hh),by exact_mod_cast he',fun i hi j hj =>
      sub_eq_zero.mp (hzero i hi j hj)⟩

end LogRank.ZeroBlock
