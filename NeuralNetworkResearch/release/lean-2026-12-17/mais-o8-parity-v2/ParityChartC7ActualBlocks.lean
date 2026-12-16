import ParityChartC7Physical
import ParityChartC7Diag
import ParityChartC7Blocks

/-! # Concrete weighted blocks of the actual C.7 derivative. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

private theorem norm_insert_base (v : Base) : ‖((0,v):Box)‖ = ‖v‖ := by
  simp [Prod.norm_def]

private theorem norm_readout_one : ‖((1,0):Box)‖ = 1 := by
  simp [Prod.norm_def]

private theorem norm_s_dir (s : ℝ) : ‖((0,s,0):Box)‖ = |s| := by
  simp [Prod.norm_def,Real.norm_eq_abs]

theorem transverse_norm_expansion {f : Box → Plane} {z : Box} {lam e : ℝ}
    (h : ‖transverseD f z-lam • ContinuousLinearMap.id ℝ Plane‖ ≤ e)
    (hγ : 1 ≤ lam-e) (x : Plane) :
    ‖x‖ ≤ ‖transverseD f z x‖ := by
  have hLam : 0 ≤ lam := by
    have hE := (norm_nonneg (transverseD f z-lam • ContinuousLinearMap.id ℝ Plane)).trans h
    linarith
  have hE := ContinuousLinearMap.le_of_opNorm_le _ h x
  change ‖transverseD f z x-lam • x‖ ≤ e*‖x‖ at hE
  have hT := norm_sub_le (transverseD f z x) (transverseD f z x-lam • x)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hLam] at hT
  nlinarith [mul_le_mul_of_nonneg_right hγ (norm_nonneg x)]

theorem actual_c7_weighted_blocks {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h₁ : rate η b m 1 z ≠ 0)
    (h₂ : rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ≠ 0)
    {C M ρ ε : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M) (hr : 0 ≤ z.1)
    (hR : |pairRate η b m z| ≤ ρ)
    (hC_rate : ‖fderiv ℝ (pairRate η b m) z‖ ≤ C)
    (hC_long : ‖fderiv ℝ (pairLongError η b m) z‖ ≤ C)
    (hC_plane : ‖fderiv ℝ (pairPlane η b m) z‖ ≤ C)
    (hC_pair : ‖fderiv ℝ (orthoPair η b m) z‖ ≤ C)
    (hDx : ∀ x : Plane, ‖x‖ ≤ ‖transverseD (pairPlane η b m) z x‖)
    (hS : M*z.1^2*C≤ε) (hT : C≤ε*M) :
    let P := fderiv ℝ (orthoPair η b m) z
    |(P (1,0)).1| ≤ ρ+C*z.1 ∧
    (∀ v : Base, |(P (0,v)).1| ≤ (C*z.1)*wBase M v) ∧
    wBase M (P (1,0)).2 ≤ M*C ∧
    ∀ v : Base, (1-ε)*wBase M v ≤ wBase M (base P 0 v) := by
  dsimp only
  let P := fderiv ℝ (orthoPair η b m) z
  have hMp : 0<M := zero_lt_one.trans_le hM
  have hMn : 0≤M := hMp.le
  have hε : 0 ≤ ε := (by positivity : 0≤M*z.1^2*C).trans hS
  have hform (v : Box) := physical_pair_derivative h₁ h₂ v
  refine ⟨?_,?_,?_,?_⟩
  · rw [hform]
    dsimp only
    rw [mul_one]
    refine (abs_add_le _ _).trans (add_le_add hR ?_)
    rw [abs_mul,abs_of_nonneg hr,mul_comm C z.1,←Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ hr
    simpa only [norm_readout_one,mul_one] using
      ContinuousLinearMap.le_of_opNorm_le _ hC_rate ((1,0):Box)
  · intro v
    rw [hform]
    dsimp only
    rw [mul_zero,zero_add,abs_mul,abs_of_nonneg hr,mul_comm C z.1,←Real.norm_eq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    have h := ContinuousLinearMap.le_of_opNorm_le _ hC_rate ((0,v):Box)
    rw [norm_insert_base] at h
    exact h.trans (mul_le_mul_of_nonneg_left (base_norm_le_weighted hM v) hC)
  · have he : ‖P (1,0)‖ ≤ C := by
      simpa only [norm_readout_one,mul_one] using
        ContinuousLinearMap.le_of_opNorm_le _ hC_pair ((1,0):Box)
    have h₂ : ‖(P (1,0)).2‖ ≤ C := (norm_snd_le _).trans he
    have h₃ : |(P (1,0)).2.1| ≤ C := by
      rw [←Real.norm_eq_abs]
      exact (norm_fst_le _).trans h₂
    have h₄ : ‖(P (1,0)).2.2‖ ≤ C := (norm_snd_le _).trans h₂
    exact max_le (mul_le_mul_of_nonneg_left h₃ hMn)
      (h₄.trans (le_mul_of_one_le_left hC hM))
  · intro v
    let y := base P 0 v
    have hy : y = (P (0,v)).2 := rfl
    have hz : ‖((0,v):Box)‖≤wBase M v := by
      rw [norm_insert_base]
      exact base_norm_le_weighted hM v
    have hS' : M*|y.1-v.1| ≤ ε*wBase M v := by
      rw [hy,hform]
      dsimp only
      simp only [mul_zero,zero_mul,add_zero,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg z.1)]
      have h := (ContinuousLinearMap.le_of_opNorm_le _ hC_long ((0,v):Box)).trans
        (mul_le_mul_of_nonneg_left hz hC)
      rw [←Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0≤M*z.1^2),
        mul_le_mul_of_nonneg_right hS (wBase_nonneg M v)]
    let L := fderiv ℝ (pairPlane η b m) z
    have he : y.2-transverseD (pairPlane η b m) z v.2 = L (0,v.1,0) := by
      rw [hy,hform]
      dsimp only
      rw [transverseD,ContinuousLinearMap.comp_apply,insertX_apply]
      change L (0,v)-L (0,0,v.2)=L (0,v.1,0)
      have hv : ((0,v):Box) = ((0,v.1,0):Box)+((0,0,v.2):Box) := by simp
      rw [hv,map_add,add_sub_cancel_right]
    have hT' : ‖y.2-transverseD (pairPlane η b m) z v.2‖ ≤ ε*wBase M v := by
      rw [he]
      have h := ContinuousLinearMap.le_of_opNorm_le _ hC_plane ((0,v.1,0):Box)
      rw [norm_s_dir] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (norm_base_s_le_weighted hMp v) hC).trans (by
        have hx := (mul_le_mul_of_nonneg_right hT (wBase_nonneg M v))
        rw [←mul_div_assoc]
        exact (div_le_iff₀ hMp).mpr (by nlinarith only [hx])))
    have hX' : ‖v.2‖ ≤ ‖y.2‖+ε*wBase M v := by
      have ht := norm_sub_le y.2 (y.2-transverseD (pairPlane η b m) z v.2)
      rw [sub_sub_cancel] at ht
      exact (hDx _).trans (ht.trans (add_le_add_left hT' _))
    have hY := abs_add_le y.1 (-(y.1-v.1))
    rw [show y.1+(-(y.1-v.1)) = v.1 by ring,abs_neg] at hY
    have hS'' : M*|v.1| ≤ wBase M y+ε*wBase M v :=
      (mul_le_mul_of_nonneg_left hY hMn).trans (by rw [mul_add]; exact add_le_add (le_max_left _ _) hS')
    have hW : wBase M v ≤ wBase M y+ε*wBase M v :=
      max_le hS'' (hX'.trans (add_le_add_right (le_max_right _ _) _))
    linarith

#print axioms actual_c7_weighted_blocks


end MAIS.CoinLine.ParityChart
