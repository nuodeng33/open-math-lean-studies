import SixSourceChartConsumer
import SixFreeProbability
import SixRadius
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- One original positive weighted scaling for all six central boxes. -/
def sixNormalize (x:Fin 31→ℝ) (L:ℝ):Fin 31→ℝ:=weightedRows 32 L⁻¹ x

theorem sixNormalize_coeff (x:Fin 31→ℝ) (L:ℝ) (i:ℕ) (hi:i<31):
    sixCenteredInput (sixNormalize x L) i=sixCenteredInput x i/L^(32-i):=by
  simp [sixNormalize,sixCenteredInput,hi,weightedRows,coeffDilation,inv_pow,div_eq_mul_inv,mul_comm]

theorem sixNormalize_restore (x:Fin 31→ℝ) (L:ℝ) (hL:0<L)
    (h:Computes (inputs ℝ) 6 (centeredPoly 32 (sixNormalize x L))):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  have he:weightedRows 32 L (sixNormalize x L)=x:=by
    funext i
    simp only [sixNormalize,weightedRows,coeffDilation,inv_pow]
    rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hL.ne'),one_mul]
  simpa only [he] using weightedComputes 32 6 L hL (sixNormalize x L) h

theorem sixNormalize_exists (γ:ℝ) (hg:γ≠0):
    ∃ L:ℝ,0<L ∧ L^3=|γ| ∧ L^2=|γ|^(2/3:ℝ):=by
  have hp:=abs_pos.mpr hg
  refine ⟨|γ|^(1/3:ℝ),Real.rpow_pos_of_pos hp _,?_,?_⟩
  · rw [←Real.rpow_natCast (|γ|^(1/3:ℝ)) 3,←Real.rpow_mul hp.le]
    norm_num
  · rw [←Real.rpow_natCast (|γ|^(1/3:ℝ)) 2,←Real.rpow_mul hp.le]
    norm_num

/-- Actual original c, gamma, Omega and q scaling, with no new chart
parameter or shifted-coefficient assumption. -/
theorem sixNormalize_top (x:Fin 31→ℝ) (L:ℝ) (hL:0<L)
    (hg:sixCenteredInput x 29≠0):
    let u:=sixCenteredInput x
    let v:=sixCenteredInput (sixNormalize x L)
    v 29=u 29/L^3 ∧ v 30/16=(u 30/16)/L^2 ∧
      sixSourceOmega v (v 30/16) (v 29)=sixSourceOmega u (u 30/16) (u 29)/L^2 ∧
      sixSourceQ v (v 30/16) (v 29)=sixSourceQ u (u 30/16) (u 29)/L^4:=by
  dsimp only
  have h29:sixCenteredInput (sixNormalize x L) 29=sixCenteredInput x 29/L^3:=
    sixNormalize_coeff x L 29 (by decide)
  have h30:sixCenteredInput (sixNormalize x L) 30/16=(sixCenteredInput x 30/16)/L^2:=by
    rw [sixNormalize_coeff x L 30 (by decide)]
    ring
  have hΩ:sixSourceOmega (sixCenteredInput (sixNormalize x L))
        (sixCenteredInput (sixNormalize x L) 30/16) (sixCenteredInput (sixNormalize x L) 29)=
      sixSourceOmega (sixCenteredInput x) (sixCenteredInput x 30/16) (sixCenteredInput x 29)/L^2:=by
    unfold sixSourceOmega
    rw [sixNormalize_coeff x L 27 (by decide),h29,h30]
    (field_simp [hL.ne',hg]; ring)
  refine ⟨h29,h30,hΩ,?_⟩
  unfold sixSourceQ
  rw [hΩ,sixNormalize_coeff x L 25 (by decide),h29,h30]
  (field_simp [hL.ne',hg]; ring)

theorem sixNormalize_gamma_sq (x:Fin 31→ℝ) (L:ℝ) (hL:0<L)
    (hL3:L^3=|sixCenteredInput x 29|):
    (sixCenteredInput (sixNormalize x L) 29)^2=1:=by
  rw [sixNormalize_coeff x L 29 (by decide),div_pow,hL3,sq_abs,
    div_self]
  intro h
  have h0:sixCenteredInput x 29=0:=(pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp h
  have hx:0<L^3:=pow_pos hL _
  rw [hL3,h0,abs_zero] at hx
  exact (lt_irrefl _ hx)

/-- The original event with 24 weighted raw coefficients yields all
25 constrained normalized raw rows: c, the twelve remaining even rows,
and the eleven odd normalized rows (gamma itself separately). The
same lemma is used by every central signed interval. -/
theorem sixNormalize_raw_of_radius (x:Fin 31→ℝ) (L:ℝ) (hL:0<L)
    (hL3:L^3=|sixCenteredInput x 29|)
    (hR:sixRadius (50*|sixCenteredInput x 29|) (sixOriginalReorder x).1.1.2≤(68/5:ℝ)*L^2):
    let v:=sixCenteredInput (sixNormalize x L)
    |v 30/16|≤17/20 ∧
      (∀ m:ℕ,3≤m→m≤14→|v (2*m)|≤(68/5:ℝ)^(16-m)) ∧
      (∀ m:ℕ,1≤m→m≤11→|v (2*m+1)/v 29|≤50*(68/5:ℝ)^(14-m)):=by
  dsimp only
  let u:=sixCenteredInput x
  let v:=sixCenteredInput (sixNormalize x L)
  let W:ℝ:=(68/5:ℝ)*L^2
  have ht:0<50*|u 29|:=by dsimp [u];rw [←hL3];positivity
  have hW:0≤W:=by dsimp [W];positivity
  have hg:u 29≠0:=by
    intro h
    have hp:0<L^3:=pow_pos hL _
    rw [hL3,show sixCenteredInput x 29=0 from h,abs_zero] at hp
    exact (lt_irrefl _ hp)
  have hev:(sixOriginalReorder x).1.1.2 ∈ sixRadiusEvent (50*|u 29|) W:=by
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
  have hevenN (m:ℕ) (hm:3≤m) (hm':m≤15):|v (2*m)|≤(68/5:ℝ)^(16-m):=by
    have hi:2*m<31:=by omega
    rw [show v (2*m)=u (2*m)/L^(32-2*m) from sixNormalize_coeff x L (2*m) hi,
      abs_div,abs_of_pos (pow_pos hL _)]
    apply (div_le_iff₀ (pow_pos hL _)).2
    calc
      _≤W^(16-m):=heven m hm hm'
      _=_:=by
        dsimp [W]
        rw [mul_pow,←pow_mul,show 2*(16-m)=32-2*m by omega]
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
  have hoddN (m:ℕ) (hm:1≤m) (hm':m≤11):
      |v (2*m+1)/v 29|≤50*(68/5:ℝ)^(14-m):=by
    have hi:2*m+1<31:=by omega
    have hv:v (2*m+1)/v 29=(u (2*m+1)/u 29)/L^(2*(14-m)):=by
      rw [show v (2*m+1)=u (2*m+1)/L^(32-(2*m+1)) from sixNormalize_coeff x L (2*m+1) hi,
        show v 29=u 29/L^3 from sixNormalize_coeff x L 29 (by decide)]
      rw [show L^(32-(2*m+1))=L^3*L^(2*(14-m)) by rw [←pow_add];congr 1;omega]
      field_simp [hL.ne',hg]
    rw [hv,abs_div,abs_of_pos (pow_pos hL _)]
    apply (div_le_iff₀ (pow_pos hL _)).2
    calc
      _≤50*W^(14-m):=hodd m hm hm'
      _=_:=by
        dsimp [W]
        rw [mul_pow,←pow_mul, mul_assoc]
  refine ⟨?_,fun m hm hm' => hevenN m hm (hm'.trans (by decide)),hoddN⟩
  have h30:=hevenN 15 (by decide) (by decide)
  change |v 30/16|≤17/20
  norm_num at h30
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<16)]
  linarith

#print axioms sixNormalize_restore
#print axioms sixNormalize_exists
#print axioms sixNormalize_top
#print axioms sixNormalize_gamma_sq
#print axioms sixNormalize_raw_of_radius
end
end ChapterSixVolume
