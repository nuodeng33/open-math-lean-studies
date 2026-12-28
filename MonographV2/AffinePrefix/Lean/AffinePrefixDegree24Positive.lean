import AffinePrefixDegree24Necessity
import AffinePrefixRatio
namespace StructureCompetition.PrefixFamilies
open Polynomial Filter Set Topology
open scoped Polynomial
noncomputable section
def H24k (Y W : ℝ[X]) (u : ℝ) : ℝ := (u*W.coeff 11+(W^2-Y).coeff 11)/2
def H24rows (Y W : ℝ[X]) (u : ℝ) (i : ℕ) : ℝ :=
  if 3 ≤ i ∧ i ≤ 10 then ((W^2-Y).coeff i+u*W.coeff i)*u^(11-i)/(H24k Y W u)^(12-i) else 0
theorem H24rows_zero (Y W : ℝ[X]) : H24rows Y W 0=fun _=>0 := by
  funext i
  unfold H24rows
  split
  · rename_i h
    have e : 11-i≠0 := by omega
    simp [zero_pow e]
  · rfl
theorem H24rows_contAt (Y W : ℝ[X]) (hR : (W^2-Y).coeff 11≠0) (i : ℕ) :
    ContinuousAt (fun u=>H24rows Y W u i) 0 := by
  have hk : Continuous (H24k Y W) := by unfold H24k;fun_prop
  have hn : H24k Y W 0≠0 := by simp only [H24k,zero_mul,zero_add];exact div_ne_zero hR (by norm_num : (2:ℝ)≠0)
  unfold H24rows
  split
  · exact (by fun_prop : Continuous fun u:ℝ=>((W^2-Y).coeff i+u*W.coeff i)*u^(11-i)).continuousAt.div
      (hk.pow _).continuousAt (pow_ne_zero _ hn)
  · exact continuousAt_const
theorem normE5_contAt {h : ℝ → ℕ→ℝ} (hc : ∀ i, ContinuousAt (fun u => h u i) 0) :
    ContinuousAt (fun u=>normE5 (h u)) 0 := by
  unfold normE5 normJ6 normC normB normL normY;fun_prop
theorem normE4_contAt {h : ℝ → ℕ→ℝ} (hc : ∀ i, ContinuousAt (fun u => h u i) 0) :
    ContinuousAt (fun u=>normE4 (h u)) 0 := by
  unfold normE4 normJ6 normC normB normL normY;fun_prop
theorem normE3_contAt {h : ℝ → ℕ→ℝ} (hc : ∀ i, ContinuousAt (fun u => h u i) 0) :
    ContinuousAt (fun u=>normE3 (h u)) 0 := by
  unfold normE3 normJ6 normC normB normL normY;fun_prop
set_option maxHeartbeats 1500000 in
theorem H24_near_positive (Y W : ℝ[X]) (hR : (W^2-Y).coeff 11≠0) :
    ∀ᶠ u in 𝓝 (0:ℝ), H24k Y W u≠0 ∧ 0<normE5 (H24rows Y W u) ∧
      0<40*normE5 (H24rows Y W u)*normE3 (H24rows Y W u)-16*(normE4 (H24rows Y W u))^2 := by
  let h := H24rows Y W
  have h0 := H24rows_zero Y W
  have hc := H24rows_contAt Y W hR
  have e5 : ContinuousAt (fun u=>normE5 (h u)) 0 := normE5_contAt hc
  have e4 : ContinuousAt (fun u=>normE4 (h u)) 0 := normE4_contAt hc
  have e3 : ContinuousAt (fun u=>normE3 (h u)) 0 := normE3_contAt hc
  have cd : ContinuousAt (fun u => 40*normE5 (h u)*normE3 (h u)-16*(normE4 (h u))^2) 0 := ((continuousAt_const.mul e5).mul e3).sub (continuousAt_const.mul (e4.pow 2))
  obtain ⟨_,_,_,_,h5,h4,h3⟩ := normalize_reference
  have z5 : 0<normE5 (h 0) := by change 0<normE5 (H24rows Y W 0);rw [h0,h5];norm_num
  have zd : 0<40*normE5 (h 0)*normE3 (h 0)-16*(normE4 (h 0))^2 := by
    change 0<40*normE5 (H24rows Y W 0)*normE3 (H24rows Y W 0)-16*(normE4 (H24rows Y W 0))^2
    rw [h0,h5,h4,h3];norm_num
  have hk : Continuous (H24k Y W) := by unfold H24k;fun_prop
  have hn : H24k Y W 0≠0 := by simp only [H24k,zero_mul,zero_add];exact div_ne_zero hR (by norm_num : (2:ℝ)≠0)
  exact (hk.continuousAt.eventually_ne hn).and
    ((e5.eventually (lt_mem_nhds z5)).and (cd.eventually (lt_mem_nhds zd)))
theorem H24_z_scale (Y W : ℝ[X]) (u : ℝ) (hu : u≠0) :
    armZ (H24 Y W u⁻¹)=u⁻¹*H24k Y W u := by
  rw [H24_Z,H24k]
  field_simp
theorem H24_actual_rows (Y W : ℝ[X]) (u : ℝ) (hu : u≠0) (hk : H24k Y W u≠0)
    (i : ℕ) (h1 : 3 ≤ i) (h2 : i ≤ 10) :
    normRows (H24 Y W u⁻¹) i=H24rows Y W u i := by
  rw [normRows,H24_z_scale Y W u hu,H24rows,ite_eq_left ⟨h1,h2⟩,H24,coeff_add,coeff_C_mul]
  interval_cases i <;> norm_num <;> field_simp <;> ring
theorem H24_actual_E {Y W : ℝ[X]} (u : ℝ) (hu : u≠0) (hk : H24k Y W u≠0) :
    let H := H24 Y W u⁻¹
    let h := H24rows Y W u
    normE5 (normRows H)=normE5 h ∧ normE4 (normRows H)=normE4 h ∧ normE3 (normRows H)=normE3 h := by
  dsimp only
  simp only [normE5,normE4,normE3,normJ6,normC,normB,normL,normY,
    H24_actual_rows Y W u hu hk 3 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 4 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 5 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 6 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 7 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 8 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 9 (by decide) (by decide),
    H24_actual_rows Y W u hu hk 10 (by decide) (by decide)]
  exact ⟨True.intro,True.intro,True.intro⟩
theorem H24_E_scales (Y W : ℝ[X]) (u : ℝ) (hu : u≠0) (hk : H24k Y W u≠0) :
    let H := H24 Y W u⁻¹
    let E := lowerRemainder H
    let z := armZ H
    let h := H24rows Y W u
    E.coeff 5=z^7*normE5 h ∧ E.coeff 4=z^8*normE4 h ∧ E.coeff 3=z^9*normE3 h := by
  let H := H24 Y W u⁻¹
  have hz : armZ H≠0 := by change armZ (H24 Y W u⁻¹)≠0;rw [H24_z_scale Y W u hu];exact mul_ne_zero (inv_ne_zero hu) hk
  obtain ⟨e5,e4,e3⟩ := H24_actual_E (Y:=Y) (W:=W) u hu hk
  have h5 := normalize_E5 H hz
  have h4 := normalize_E4 H hz
  have h3 := normalize_E3 H hz
  rw [e5,div_eq_iff (pow_ne_zero _ hz)] at h5
  rw [e4,div_eq_iff (pow_ne_zero _ hz)] at h4
  rw [e3,div_eq_iff (pow_ne_zero _ hz)] at h3
  exact ⟨h5.trans (mul_comm ..),h4.trans (mul_comm ..),h3.trans (mul_comm ..)⟩
theorem H24_positive (Y W : ℝ[X]) (hR : (W^2-Y).coeff 11≠0) :
    ∃ t>0, let E := lowerRemainder (H24 Y W t)
      E.coeff 5≠0 ∧ 0<40*E.coeff 5*E.coeff 3-16*(E.coeff 4)^2 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (H24_near_positive Y W hR)
  let u := δ/2
  have hu : 0<u := by dsimp [u];linarith
  have hu' : dist u 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hu];dsimp [u];linarith
  obtain ⟨hk,h5,hdisc⟩ := h hu'
  let z := armZ (H24 Y W u⁻¹)
  have hz : z≠0 := by unfold z; rw [H24_z_scale Y W u hu.ne'];exact mul_ne_zero (inv_ne_zero hu.ne') hk
  obtain ⟨e5,e4,e3⟩ := H24_E_scales Y W u hu.ne' hk
  refine ⟨u⁻¹,inv_pos.mpr hu,?_⟩
  dsimp only
  constructor
  · rw [e5];exact mul_ne_zero (pow_ne_zero _ hz) h5.ne'
  · rw [e5,e4,e3]
    have ep : 0<z^16 := by rw [show 16=8*2 by norm_num,pow_mul];exact sq_pos_of_ne_zero (pow_ne_zero _ hz)
    have he := mul_pos ep hdisc
    change 0<(armZ (H24 Y W u⁻¹))^16*(40*normE5 (H24rows Y W u)*normE3 (H24rows Y W u)-16*(normE4 (H24rows Y W u))^2) at he
    nlinarith only [he]
#print axioms H24_positive
end
end StructureCompetition.PrefixFamilies
