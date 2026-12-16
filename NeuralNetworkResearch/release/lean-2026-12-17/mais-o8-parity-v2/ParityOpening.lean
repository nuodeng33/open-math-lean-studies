import ParityStay

/-! Inverse for the full-dimensional positive chart, not a slice. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Real Filter
open scoped Topology

variable {α d δ : ℝ} {w : W}

def decode (α : ℝ) (z : Row) : Phase :=
  (α^4, z.1/α, longitudinal (α • z.2), (α^4*(z.1/α))⁻¹ • lateral (α • z.2))

def start (α d : ℝ) (w : W) : Row := (α*d, α⁻¹ • axis (α^4) d C0 w)

theorem decode_inv (hα : 0 < α) {z : Row} (hz : 0 < z.1) :
    unpack.symm z = lift α 1 (decode α z) := by
  let c := α^4*(z.1/α)
  have hc : c ≠ 0 := by unfold c; positivity
  funext j
  change z = (1*α*(z.1/α),α⁻¹ • axis (α^4) (z.1/α) (longitudinal (α • z.2))
    (c⁻¹ • lateral (α • z.2)))
  rw [axis,T_ratio,show α^4*(z.1/α)=c from rfl,smul_smul,mul_inv_cancel₀ hc,one_smul,
    split_hidden,inv_smul_smul₀ hα.ne',one_mul,mul_div_cancel₀ _ hα.ne']

theorem lateral_axis (b d s : ℝ) (w : W) : lateral (axis b d s w) = (b*d) • w := by
  rw [lateral,longitudinal_axis,axis,add_sub_cancel_left]
  ext <;> norm_num [T,eps] <;> ring

theorem decode_start (hα : 0 < α) (hd : 0 < d) (w : W) :
    decode α (start α d w) = (α^4,d,C0,w) := by
  simp only [decode,start,mul_div_cancel_left₀ _ hα.ne',smul_inv_smul₀ hα.ne',
    lateral_axis,longitudinal_axis]
  rw [inv_smul_smul₀ (show α^4*d ≠ 0 by positivity)]

theorem decode_cont (hα : 0 < α) {z : Row} (hz : 0 < z.1) :
    ContinuousAt (decode α) z := by
  have he : α^4*(z.1/α) ≠ 0 := by positivity
  unfold decode
  fun_prop (disch := first | assumption | positivity)

def topCost (η : ℝ) := (1+Qhi)/Kval*size V/η
def lowerCost (η : ℝ) := (topCost η + tRay η C0)/2

theorem cost_room {η : ℝ} (hη : 0 < η) :
    tRay η C0 < lowerCost η ∧ lowerCost η < topCost η ∧ topCost η < 47/η := by
  have hk := constants.1
  have hv := constants.2.1
  have hx : C0^2 < (1+Qhi)/Kval := by
    rw [lt_div_iff₀ hk]
    have h := constants0.2.1
    rw [qRay] at h
    linarith only [h,constants0.2.2.2.2.2.2]
  have hy : tRay η C0 < topCost η :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hx hv) hη
  have hz : topCost η < 47/η := by
    apply div_lt_div_of_pos_right _ hη
    rw [div_mul_eq_mul_div]
    exact (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (show 1+Qhi < 2 by norm_num [Qhi]) hv) hk).trans constants.2.2.1
  unfold lowerCost
  exact ⟨by linarith only [hy],by linarith only [hy],hz⟩

theorem base_cost (α : ℝ) (w : W) : energy (start α 0 w) = tRay (α^2) C0 := by
  have hv := ray_size C0
  simp only [start,energy,axis,mul_zero,zero_smul,add_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,tRay,mul_pow,inv_pow,
    div_eq_mul_inv]
  unfold size at hv ⊢
  linear_combination (α^2)⁻¹ * hv

def opening (α δ R : ℝ) := {z : Row | 0 < z.1 ∧ z.1 < R ∧
   room δ (decode α z) ∧ (decode α z).2.2.2 ∈ core false ∧ energy z < lowerCost (α^2)}

theorem opening_open (hα : 0 < α) (δ R : ℝ) : IsOpen (opening α δ R) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨hz,hR,⟨hb,hd,hr⟩,hw,he⟩ := hz
  have hc := decode_cont hα hz
  have h1 : ContinuousAt (fun r : Row => energy r) z := by unfold energy;fun_prop
  have h2 : ContinuousAt (fun r : Row =>
      (1-roof)*|(decode α r).2.2.1-C0|+(decode α r).2.1) z := by fun_prop
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hz),
    continuous_fst.continuousAt.eventually (gt_mem_nhds hR),
    hc.snd.fst.eventually (lt_mem_nhds hd), h2.eventually (gt_mem_nhds hr),
    hc.snd.snd.snd.eventually ((core_open false).eventually_mem hw),
    h1.eventually (gt_mem_nhds he)] with v hv hr' hd' h2' hw' he'
  exact ⟨hv,hr',⟨hb,hd',h2'⟩,hw',he'⟩

theorem opening_nonempty (hα : 0 < α) (hδ : α^4 < δ) {R : ℝ} (hR : 0 < R) :
    (opening α δ R).Nonempty := by
  obtain ⟨w,hw⟩ := core_exists false
  have hh : 0 < (1-roof)*δ :=
    mul_pos (sub_pos.mpr constants0.2.2.2.2.1) ((pow_pos hα _).trans hδ)
  have h1 : energy (start α 0 w) < lowerCost (α^2) := by
    rw [base_cost];exact (cost_room (sq_pos_of_pos hα)).1
  have h2 : Continuous fun d => energy (start α d w) := by
    unfold energy start axis;fun_prop
  have h3 : ∀ᶠ d in 𝓝 (0:ℝ), d < (1-roof)*δ ∧ d < R/α ∧ energy (start α d w) < lowerCost (α^2) :=
    (eventually_lt_nhds hh).and ((eventually_lt_nhds (div_pos hR hα)).and
      (h2.continuousAt.eventually (gt_mem_nhds h1)))
  have h4 : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hk,hr,he⟩ := (h4.and (h3.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨start α d w,mul_pos hα hd,?_,?_,?_,he⟩
  · change α*d < R
    rw [mul_comm];exact (lt_div_iff₀ hα).mp hr
  · rw [decode_start hα hd]
    simp only [room,abs_of_pos (pow_pos hα 4),sub_self,abs_zero,mul_zero,zero_add]
    exact ⟨hδ,hd,hk⟩
  · rw [decode_start hα hd]
    exact hw

end MAIS.CoinLine.Parity.Original
