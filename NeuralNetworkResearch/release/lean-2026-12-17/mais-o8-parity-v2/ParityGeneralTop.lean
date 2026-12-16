import ParityGeneralNegative
/-! # Top-row weight rules out a nonnegative coin slope in the positive-price orientation -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem top_weight (hp : Epsilon ε) {i : Datum L} (h : c i = L) :
    weight ε i = largeWeight L ε * minWeight L ε := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast (encoded i).2.1.trans_eq h
  rw [weight,if_pos ((encoded i).2.2.2.2.mpr h)]
  unfold largeWeight minWeight
  have hε := hp.1
  field_simp
  ring

theorem rising_lambda_negative (hp : Epsilon ε) (hL : 8 ≤ L)
    (hW : 2*(L:ℝ) ≤ largeWeight L ε) {U : Hidden} {l : ℝ}
    (hs : widthShape L U l) (hb : 0 < U.2.1) (he : balanced L ε U) : l < 0 := by
  classical
  by_contra! hl
  have maxPos (x : ℝ) : max (U.2.1*x) 0 = U.2.1*max x 0 := by
    rw [mul_max_of_nonneg _ _ hb.le,mul_zero]
  let K := minWeight L ε * U.2.1
  let H (p : ℕ) := max ((p:ℝ)-hR L+l*L) 0
  have hk : 0 < K := by
    have : 0 < L := by omega
    have := hp.1
    unfold K minWeight
    positivity
  let pl (i : Datum L) := weight ε i * max (g U i) 0
  have hbal : (∑ i ∈ (univ : Finset (Datum L)).filter (fun i => p i < c i), pl i) =
      ∑ i ∈ (univ : Finset (Datum L)).filter (fun i => c i < p i), pl i := by
    apply sub_eq_zero.mp
    rw [sum_filter,sum_filter,←sum_sub_distrib]
    refine (sum_congr rfl ?_).trans he
    intro i _
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
    · simp [pl,label,h,h.not_gt,mul_assoc]
    · simp [pl,label,h,h.not_gt,mul_assoc]
  let F := ∑ j ∈ range L, H j
  have hF : 0 ≤ F := sum_nonneg (fun j _ => le_max_right _ _)
  have htop : largeWeight L ε * K * F ≤
      ∑ i ∈ (univ : Finset (Datum L)).filter (fun i => p i < c i), pl i := by
    let i₀ : Fin L := ⟨0,by omega⟩
    let φ : Fin L → Datum L := fun j => (i₀,j)
    have hf (j : Fin L) : p (φ j) = j.val ∧ c (φ j) = L := by
      unfold p c φ i₀
      simpa only [Nat.sub_zero,if_pos j.isLt,and_self]
    have hmap (j : Fin L) : pl (φ j) = largeWeight L ε*K*H j := by
      obtain ⟨hP,hC⟩ := hf j
      unfold pl K H
      rw [top_weight hp hC, shape_gate hs,hP,hC,maxPos,show (j.val:ℝ)+l*L-hR L=(j.val:ℝ)-hR L+l*L by ring]
      ring
    have hφ : Function.Injective φ := fun _ _ h => congrArg Prod.snd h
    calc
      _ = ∑ j : Fin L, pl (φ j) := by
        simp only [hmap,←mul_sum,F]
        rw [Fin.sum_univ_eq_sum_range]
      _ = ∑ i ∈ univ.image φ, pl i := (sum_image hφ.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
          intro j hj
          obtain ⟨i,_,rfl⟩ := mem_image.mp hj
          exact mem_filter.mpr ⟨mem_univ _,by rw [(hf i).1,(hf i).2];exact i.isLt⟩)
        (fun i _ _ => mul_nonneg (weight_pos hp.1 hp.2 i).le (le_max_right _ _))
  have hneg : (∑ i ∈ (univ : Finset (Datum L)).filter (fun i => c i < p i), pl i) ≤
      (L:ℝ)*K*(F+H L) := by
    have hd (i : Datum L) (hi : c i < p i) : p i = i.2.val+1 := by
      unfold p at hi ⊢
      split_ifs at hi ⊢ <;> omega
    have hz (i : Datum L) (hi : c i < p i) : pl i ≤ K*H (i.2.val+1) := by
      unfold pl K H
      rw [negative_plain hi,shape_gate hs,hd i hi,maxPos,←mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk.le
      have hh := mul_le_mul_of_nonneg_left (show (c i:ℝ) ≤ L by exact_mod_cast (encoded i).2.2.1) hl
      exact max_le_max (by linarith only [hh]) le_rfl
    calc
      _ ≤ ∑ i : Datum L, K*H (i.2.val+1) := by
        rw [sum_filter]
        exact sum_le_sum fun i _ => by
          by_cases hi : c i < p i
          · simpa only [if_pos hi] using hz i hi
          · rw [if_neg hi];exact mul_nonneg hk.le (le_max_right _ _)
      _ = (L:ℝ)*K*(∑ j : Fin L, H (j.val+1)) := by
        rw [Fintype.sum_prod_type]
        simp [←mul_sum,mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) hk.le)
        have h₁ := Fin.sum_univ_succ (n:=L) (f:=fun j : Fin (L+1) => H j)
        have h₂ := Fin.sum_univ_castSucc (n:=L) (f:=fun j : Fin (L+1) => H j)
        simp only [Fin.val_zero,Fin.val_succ,Fin.coe_castSucc,Fin.val_last] at h₁ h₂
        have hF' : ∑ j : Fin L, H j.val = F := Fin.sum_univ_eq_sum_range H L
        have hH0 : 0 ≤ H 0 := le_max_right _ _
        linarith only [h₁,h₂,hF',hH0]
  have hlB : (4:ℝ) ≤ (L:ℝ)-hR L := by
    have h : 4 ≤ L-ceiling L := by unfold ceiling;omega
    have hle := (half_bounds L).1
    have he : (4:ℝ) ≤ ((L-ceiling L:ℕ):ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hle] at he
    exact he
  have hH : H L = (L:ℝ)-hR L+l*L := by
    unfold H
    exact max_eq_left (by linarith only [hlB,mul_nonneg hl (Nat.cast_nonneg L)])
  have hL1 : L-1 ∈ range L := mem_range.mpr (by omega)
  have hL2 : L-2 ∈ (range L).erase (L-1) := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have htwo : H L < F := by
    have ha := single_le_sum (f:=H) (fun i _ => le_max_right _ _) hL2
    have hb := sum_erase_add (range L) H hL1
    have hc₁ : ((L-1:ℕ):ℝ) = L-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hc₂ : ((L-2:ℕ):ℝ) = L-2 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
    have he₁ := le_max_left (((L-1:ℕ):ℝ)-hR L+l*L) (0:ℝ)
    have he₂ := le_max_left (((L-2:ℕ):ℝ)-hR L+l*L) (0:ℝ)
    change _ ≤ H _ at he₁ he₂
    rw [hc₁] at he₁;rw [hc₂] at he₂
    rw [hH]
    unfold F
    linarith only [hlB,mul_nonneg hl (Nat.cast_nonneg L),ha,hb,he₁,he₂]
  have hh := htop.trans (hbal.le.trans hneg)
  have hcomp := mul_le_mul_of_nonneg_right hW (mul_nonneg hk.le hF)
  have hcontr := mul_lt_mul_of_pos_left htwo (show 0 < (L:ℝ)*K by positivity)
  linarith only [hh,hcomp,hcontr]

#print axioms rising_lambda_negative


end MAIS.CoinLine.ParityGeneral
