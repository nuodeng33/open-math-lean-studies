import ParitySameNearSpectrum

/-! Fixed-data lower bound on the actual jump between the two masks.
It removes any assumption of a lower spectral gap at a varying endpoint. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Matrix MeasureTheory
open scoped Matrix
attribute [local irreducible] live

def nearGap : ℝ := (minWeight L eps/2)^2
def nearSpectralStep : ℝ := nearGap/1000000000000

theorem nearGap_pos : 0 < nearGap := by norm_num [nearGap,minWeight,L,eps]
theorem nearSpectralStep_pos : 0 < nearSpectralStep := by
  exact div_pos nearGap_pos (by norm_num)

private theorem size_jump_floor {M : Finset Site} {t : Site} (ht : t ∉ M) :
    nearGap ≤ size (gradient0 (insert t M)-gradient0 M) := by
  rw [insert_grad ht,add_sub_cancel_left]
  have hw : minWeight L eps ≤ weight eps t := by
    rw [weight, minWeight]
    rw [le_add_iff_nonneg_left]
    split
    · exact div_nonneg (sub_nonneg.mpr input.2.2.2.1.le) (by positivity)
    · exact le_rfl
  have hc : |coeff0 t| = weight eps t / 2 := by
    rw [coeff0,abs_mul,abs_label,mul_one,abs_of_nonneg]
    exact div_nonneg (weight_pos input.2.2.1 input.2.2.2.1.le t).le (by norm_num)
  have h1 : 0 ≤ minWeight L eps/2 := by
    norm_num [minWeight,L,eps]
  have h2 : minWeight L eps/2 ≤ |coeff0 t| := by
    rw [hc]
    gcongr
  have H := pow_le_pow_left₀ h1 h2 2
  rw [sq_abs] at H
  unfold nearGap
  apply H.trans
  show (coeff0 t)^2 ≤ (coeff0 t*1)^2 + (coeff0 t*(p t:ℝ))^2 + (coeff0 t*(c t:ℝ))^2
  rw [mul_one]
  nlinarith only [sq_nonneg (coeff0 t*(p t:ℝ)),sq_nonneg (coeff0 t*(c t:ℝ))]

private theorem size_neg_same (U : Hidden) : size (-U)=size U := by
  simp [size]

private theorem size_two_coords {e : Fin 3 → Hidden} (h : IsDotON e)
    (α β γ : ℝ) :
    size (β • e 0 + γ • e 1 - α • e 0)= (α-β)^2+γ^2 := by
  have hadd (A X Y : Hidden) : dot A (X+Y) = dot A X+dot A Y := by
    rw [dot_swap A,dot_add_left,dot_swap X,dot_swap Y]
  have hsub (A X Y : Hidden) : dot A (X-Y) = dot A X-dot A Y := by
    rw [dot_swap A,dot_sub_left,dot_swap X,dot_swap Y]
  have hsmul (A X : Hidden) (d : ℝ) : dot A (d • X) = d*dot A X := by
    rw [dot_swap A,dot_smul_left,dot_swap X]
  simp only [←dot_size,dot_sub_left,dot_add_left,dot_smul_left,hadd,hsub,hsmul,h 0 0,h 0 1,h 1 0,h 1 1]
  norm_num
  ring

theorem actual_near_spectrum {η : ℝ} {U : Hidden} {t : Site}
    (he : 0 < η) (he' : η ≤ nearSpectralStep)
    (ht : g U t = 0) (hb : balanced U) (htop : ∃ i : Site, c i=L ∧ 0<g U i)
    (hq : 0 < limitQ η U - 1) (hq' : limitQ η U - 1 < 1)
    (hnear : (2-limitQ η U)^2 ≤ 16000000*η^2) :
    ∀ (M N : Finset Site),
    (M=live L U ∧ N=insert t (live L U) ∨ M=insert t (live L U) ∧ N=live L U) →
    ∃ (e : Fin 3 → Hidden) (α β γ r : ℝ),
       IsDotON e ∧ gradient0 M=α • e 0 ∧ gradient0 N=β • e 0+γ • e 1 ∧
       1 < r ∧ pencil (limitQ η U-1) (η*α) (η*β) (η*γ) r = 0 ∧
       (∀ s > 1, pencil (limitQ η U-1) (η*α) (η*β) (η*γ) s = 0 → s = r) ∧
       deriv (pencil (limitQ η U-1) (η*α) (η*β) (η*γ)) r < 0 ∧
       ∀ s ≤ 0, 0 < pencil (limitQ η U-1) (η*α) (η*β) (η*γ) s := by
  intro M N hMN
  have ht0 : t ∉ live L U := by rw [mem_live,ht];exact lt_irrefl _
  obtain ⟨h0,h1,h01,h10⟩ := independent_live_insert ht htop
  have hu0 : U ≠ 0 := by
    intro hU
    obtain ⟨i,_,hi⟩ := htop
    simp [hU,g,gate] at hi
  have hpts :
      gradient0 M ≠ 0 ∧ (∀ z : ℝ,gradient0 N ≠ z • gradient0 M) ∧
      Frozen.Admits M U ∧ Frozen.Admits N U ∧ nearGap ≤ size (gradient0 N-gradient0 M) := by
    rcases hMN with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h0,h01,admits_live U,admits_insert_tie ht,size_jump_floor ht0⟩
    · refine ⟨h1,h10,admits_insert_tie ht,admits_live U,?_⟩
      rw [←neg_sub (gradient0 (insert t (live L U))),size_neg_same]
      exact size_jump_floor ht0
  obtain ⟨e,α,β,γ,hON,hα,hγ,hM,hN⟩ := buildOrtho hpts.1 hu0
    (gradient_radial hpts.2.2.1 hb) (gradient_radial hpts.2.2.2.1 hb) hpts.2.1
  have hu (i : Fin 3) (P : Finset Site) :
      |dot (gradient0 P) (e i)| ≤ 600 := unit_gradient_bound (by simpa using hON i i) P
  have hαb : |α| ≤ 600 := by
    have H := hu 0 M
    simpa [hM,dot_smul_left,hON 0 0] using H
  have hβb : |β| ≤ 600 := by
    have H := hu 0 N
    simpa [hN,dot_add_left,dot_smul_left,hON 0 0,hON 1 0] using H
  have hγb : |γ| ≤ 600 := by
    have H := hu 1 N
    simpa [hN,dot_add_left,dot_smul_left,hON 0 1,hON 1 1] using H
  have hgap := hpts.2.2.2.2
  rw [hM,hN,size_two_coords hON α β γ] at hgap
  have hband : 1-(limitQ η U-1) ≤ 4000*η := by
    by_contra! H
    have H2 := pow_lt_pow_left₀ H (show 0 ≤ 4000*η by positivity) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [H2,hnear]
  have hη1 : η ≤ 1 := he'.trans (by norm_num [nearSpectralStep,nearGap,minWeight,L,eps])
  have hsmall : 3*4000*(600:ℝ)^2*η+(2*600^2)^2*η^2/3 < nearGap := by
    have Hη := mul_le_mul_of_nonneg_right hη1 he.le
    have HD : 1000000000000 * η ≤ nearGap := by
      unfold nearSpectralStep at he'
      linarith only [he']
    linarith only [Hη,HD,he]
  obtain ⟨r,hr,hr0,hunique,hsimple⟩ := pencil_near_scale hq hq' he
    (by norm_num : (0:ℝ) < 600) (by norm_num : (0:ℝ) ≤ 4000) nearGap_pos
    hband hαb hβb hγb hgap hα.ne' hγ.ne' hsmall
  refine ⟨e,α,β,γ,r,hON,hM,hN,hr,hr0,hunique,hsimple,?_⟩
  have hηs : 600*η ≤ 1 := by
    have hconst : 600*nearSpectralStep ≤ 1 := by norm_num [nearSpectralStep,nearGap,minWeight,L,eps]
    exact (mul_le_mul_of_nonneg_left he' (by norm_num)).trans hconst
  have hb1 : |η*α| ≤ 1 := by
    rw [abs_mul,abs_of_pos he]
    nlinarith only [hηs,mul_le_mul_of_nonneg_left hαb he.le]
  have hb2 : |η*β| ≤ 1 := by
    rw [abs_mul,abs_of_pos he]
    nlinarith only [hηs,mul_le_mul_of_nonneg_left hβb he.le]
  have hxy : -1 ≤ η*α*(η*β) := by
    have H := mul_le_mul hb1 hb2 (abs_nonneg _) (zero_le_one' ℝ)
    rw [←abs_mul,mul_one] at H
    exact (abs_le.mp H).1
  exact fun s hs => pencil_pos_nonpositive hq hxy hs

#print axioms nearSpectralStep_pos
#print axioms actual_near_spectrum
end MAIS.CoinLine.Parity.SingleTail
