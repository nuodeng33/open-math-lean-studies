module

public import MAISDecaySymmetry

@[expose] public section
/-! Channel checks for the two accurate rows. Use conjugation
invariance for the continuous tilt and finite integer weights for the
four-point plus parity tilt. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
open scoped Classical

def κ₁ : ℝ := 5265 / 84938

theorem channel_perm (f : S5 → ℝ) (x y : Fin 5) :
    channel f x y = ∑ s : S5, if s x = y then prior f s else 0 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s x = y <;> simp [h]

theorem fixed_relabel (s σ : S5) :
    fixedCount Finset.univ (σ*s*σ⁻¹) = fixedCount Finset.univ s := by
  have h (e : S5) : fixedCount Finset.univ e = ∑ i, if e i = i then (1:ℕ) else 0 := by
    simp [fixedCount]
  rw [h,h]
  symm
  apply Fintype.sum_equiv σ
  intro i
  simp

theorem channel_swap (t : ℝ) (x y : Fin 5) (σ : S5) :
    channel (pointScore Finset.univ t) x y =
      channel (pointScore Finset.univ t) (σ x) (σ y) := by
  rw [channel_perm,channel_perm]
  apply Fintype.sum_equiv ((Equiv.mulLeft σ).trans (Equiv.mulRight σ⁻¹))
  intro s
  have hh : prior (pointScore Finset.univ t) (σ*s*σ⁻¹) =
      prior (pointScore Finset.univ t) s := by
    unfold prior pointScore
    rw [fixed_relabel]
  change _ = if (σ*s*σ⁻¹) (σ x) = σ y then prior (pointScore Finset.univ t) (σ*s*σ⁻¹) else 0
  rw [hh]
  simp

theorem channel_five_self (t : ℝ) (x : Fin 5) :
    channel (pointScore Finset.univ t) x x =
      fiveTilt (pointSet x) (Real.exp t) / fiveTilt permutations (Real.exp t) := by
  let b := Real.exp (-t)
  have he (s : S5) :
      Real.exp (pointScore Finset.univ t s) = b * (Real.exp t) ^ fixedCount Finset.univ s := by
    unfold b pointScore
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring
  have hb : 0 < b := Real.exp_pos _
  rw [channel_perm,← Finset.sum_filter]
  unfold prior rowMass
  simp only [he,← Finset.sum_div,← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hb.ne']
  simp only [fiveTilt,pointSet,permutations_eq_univ]

theorem profile_five {t : ℝ} (x : Fin 5)
    (hm : 1-fiveTilt (pointSet x) (Real.exp t) / fiveTilt permutations (Real.exp t) = 10*κ₁) :
    Profile x (pointScore Finset.univ t) (1/5) (10*κ₁) := by
  let f := pointScore Finset.univ t
  have hc : channel f x x = 1-10*κ₁ := by
    unfold f
    rw [channel_five_self]
    linarith only [hm]
  have ho (y : Fin 5) (hy : y ≠ x) : 1/5*(10*κ₁) < channel f x y := by
    have h (z : Fin 5) : channel f x z = channel f x y +
        (if x=z then channel f x x-channel f x y else 0) := by
      by_cases hz : x=z
      · subst z; simp
      have H := channel_swap t x z (Equiv.swap z y)
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hz hy.symm] at H
      rw [if_neg hz,add_zero]
      exact H
    have hh := Finset.sum_congr rfl (fun z (_ : z ∈ Finset.univ) => h z)
    rw [channel_total,Finset.sum_add_distrib] at hh
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,hc] at hh
    unfold κ₁ at hh ⊢
    linarith only [hh]
  apply profile_point hc ho
  intro y hy
  have h := channel_swap t x y (Equiv.swap x y)
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  exact (ho y hy).trans_eq h

theorem four_law (s : S5) : prior rowTwoScore s = (fourParityWeight s:ℝ) / 84938 := by
  let b := Real.exp (-(4/5*Real.log 2 + Real.log (568/81)/2))/81
  have hb : 0 < b := by unfold b; positivity
  have he (t : S5) : Real.exp (rowTwoScore t) = b * fourParityWeight t := by
    rw [four_parity_weights_eq_exp]
    unfold b
    rw [show ∀ x y : ℝ, x/81 * (81*y) = x*y by intros;ring, ← Real.exp_add]
    have h4 : firstFour.card = 4 := by decide
    unfold rowTwoScore pointScore parityScore
    rw [h4]
    congr 1
    split_ifs <;> norm_num <;> ring
  have ht : (∑ s : S5, (fourParityWeight s:ℝ)) = 84938 := by
    have hh := four_parity_balance.1
    unfold totalWeight at hh
    rw [permutations_eq_univ] at hh
    rw [← Nat.cast_sum,hh]
    norm_num
  unfold prior rowMass
  simp only [he,← Finset.mul_sum,ht]
  rw [mul_div_mul_left _ _ hb.ne']

theorem channel_four (x y : Fin 5) :
    channel rowTwoScore x y = (pointWeight fourParityWeight x y:ℝ) / 84938 ∧
    channel rowTwoScore y x = (reversePointWeight fourParityWeight x y:ℝ) / 84938 := by
  rw [channel_perm,channel_perm]
  unfold pointWeight reversePointWeight
  simp only [permutations_eq_univ,Nat.cast_sum,Finset.sum_div,four_law]
  constructor
  · refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun s _ => ?_
    have h : s⁻¹ x = y ↔ s y = x := (Equiv.symm_apply_eq s).trans eq_comm
    simp only [h]; split_ifs <;> simp

theorem profile_four (i : Fin 4) :
    Profile (firstFourEmbedding i) rowTwoScore (1/5) (10*κ₁) := by
  obtain ⟨_,hc,_,_,_,hh,_⟩ := four_parity_balance
  apply profile_point
  · rw [(channel_four _ _).1,hc]
    norm_num [κ₁]
  · intro y hy
    rw [(channel_four _ _).1]
    have h := (hh i y hy).1
    have hs : (12331:ℝ) ≤ pointWeight fourParityWeight (firstFourEmbedding i) y := by exact_mod_cast h
    unfold κ₁
    linarith only [hs]
  · intro y hy
    rw [(channel_four _ _).2]
    have h := (hh i y hy).2
    have hs : (12331:ℝ) ≤ reversePointWeight fourParityWeight (firstFourEmbedding i) y := by exact_mod_cast h
    unfold κ₁
    linarith only [hs]

#print axioms profile_five
#print axioms profile_four
end
end MAIS.CosetSelection
