import SixSourceGammaDominant
import SixShiftScaleBound
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The exact rowwise radius of the original 24 coordinates supplies
raw source bounds at every nonnegative scale z, including q and
Omega dominant scales. No gamma normalization is assumed here. -/
theorem sixSourceRawAtRadius (x:Fin 31→ℝ) (z:ℝ) (hz:0≤z)
    (hg:sixCenteredInput x 29≠0)
    (hR:sixRadius (50*|sixCenteredInput x 29|) (sixOriginalReorder x).1.1.2≤(68/5:ℝ)*z):
    let u:=sixCenteredInput x
    |u 30/16|≤(68/5:ℝ)*z/16 ∧
      (∀ m:ℕ,3≤m→m≤14→|u (2*m)|≤((68/5:ℝ)*z)^(16-m)) ∧
      (∀ m:ℕ,1≤m→m≤11→|u (2*m+1)/u 29|≤50*((68/5:ℝ)*z)^(14-m)):=by
  dsimp only
  let u:=sixCenteredInput x
  let W:ℝ:=(68/5:ℝ)*z
  have ht:0<50*|u 29|:=mul_pos (by norm_num) (abs_pos.mpr hg)
  have hW:0≤W:=by dsimp [W];positivity
  have hev:(sixOriginalReorder x).1.1.2∈sixRadiusEvent (50*|u 29|) W:=by
    rw [←sixRadius_event ht hW]
    exact hR
  obtain ⟨_,he,ho,_,_,_⟩:=sixOriginalReorder_values x
  have heven (m:ℕ) (hm:3≤m) (hm':m≤15):|u (2*m)|≤W^(16-m):=by
    let i:Fin 13:=⟨15-m,by omega⟩
    have hi:2*m<31:=by omega
    have h:=hev.1 i
    change |(sixOriginalReorder x).1.1.2.1 i|≤W^(i.val+1) at h
    rw [he i] at h
    have hidx:(⟨30-2*i.val,by omega⟩:Fin 31)=⟨2*m,hi⟩:=by
      apply Fin.ext
      dsimp [i]
      omega
    rw [hidx,show i.val+1=16-m by dsimp [i];omega] at h
    simpa [u,sixCenteredInput,hi] using h
  have hodd (m:ℕ) (hm:1≤m) (hm':m≤11):|u (2*m+1)/u 29|≤50*W^(14-m):=by
    let i:Fin 11:=⟨11-m,by omega⟩
    have hi:2*m+1<31:=by omega
    have h:=hev.2 i
    change |(sixOriginalReorder x).1.1.2.2 i|≤(50*|u 29|)*W^(i.val+3) at h
    rw [ho i] at h
    have hidx:(⟨23-2*i.val,by omega⟩:Fin 31)=⟨2*m+1,hi⟩:=by
      apply Fin.ext
      dsimp [i]
      omega
    rw [hidx,show i.val+3=14-m by dsimp [i];omega] at h
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hg)).2
    calc
      _≤(50*|u 29|)*W^(14-m):=by simpa [u,sixCenteredInput,hi] using h
      _=_:=by ring
  refine ⟨?_,fun m hm hm' => heven m hm (hm'.trans (by decide)),hodd⟩
  have h30:=heven 15 (by decide) (by decide)
  change |u 30/16|≤W/16
  norm_num at h30
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<16)]
  exact div_le_div_of_nonneg_right h30 (by norm_num)

/-- All four actual entries of the original maximum dominate their
sources, including gamma squared of weight three. -/
theorem sixSourceMax_bounds (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0):
    let u:=sixCenteredInput x
    let z:=sixSourceMax x
    0<z ∧
      sixRadius (50*|u 29|) (sixOriginalReorder x).1.1.2≤(68/5:ℝ)*z ∧
      |sixSourceOmega u (u 30/16) (u 29)|≤(19/3:ℝ)*z ∧
      |sixSourceQ u (u 30/16) (u 29)|≤3249*z^2 ∧ (u 29)^2≤z^3:=by
  dsimp only
  let u:=sixCenteredInput x
  let γ:=u 29
  let Z:=sixRadius (50*|γ|) (sixOriginalReorder x).1.1.2
  let q:=sixSourceQ u (u 30/16) γ
  let Ω:=sixSourceOmega u (u 30/16) γ
  let z:=sixSourceMax x
  have hR:Z/(68/5)≤z:=(le_max_left _ _).trans (le_max_left _ _)
  have hy:|γ|^(2/3:ℝ)≤z:=(le_max_right _ _).trans (le_max_left _ _)
  have hq:Real.sqrt |q|/57≤z:=(le_max_left _ _).trans (le_max_right _ _)
  have hΩ:|Ω|/(19/3)≤z:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨L,hL,hL3,hL2⟩:=sixNormalize_exists γ hg
  have hz:0<z:=(Real.rpow_pos_of_pos (abs_pos.mpr hg) _).trans_le hy
  have hZ:Z≤(68/5:ℝ)*z:=by
    have h:Z≤z*(68/5:ℝ):=(div_le_iff₀ (by norm_num:(0:ℝ)<68/5)).mp hR
    simpa [mul_comm] using h
  have hΩ1:|Ω|≤(19/3:ℝ)*z:=by
    have h:|Ω|≤z*(19/3:ℝ):=(div_le_iff₀ (by norm_num:(0:ℝ)<19/3)).mp hΩ
    simpa [mul_comm] using h
  have hq1:Real.sqrt |q|≤57*z:=by
    have h:Real.sqrt |q|≤z*(57:ℝ):=(div_le_iff₀ (by norm_num:(0:ℝ)<57)).mp hq
    simpa [mul_comm] using h
  have hq2:|q|≤3249*z^2:=by
    have h:=pow_le_pow_left₀ (Real.sqrt_nonneg |q|) hq1 2
    rw [Real.sq_sqrt (abs_nonneg q)] at h
    exact h.trans_eq (by ring)
  have hγ2:γ^2≤z^3:=by
    calc
      γ^2=|γ|^2:=(sq_abs γ).symm
      _=(L^2)^3:=by rw [←hL3];ring
      _≤z^3:=pow_le_pow_left₀ (by positivity) (hL2.trans_le hy) _
  exact ⟨hz,hZ,hΩ1,hq2,hγ2⟩

#print axioms sixSourceRawAtRadius
#print axioms sixSourceMax_bounds
end
end ChapterSixVolume
