module

public import Ch4.Reciprocal

@[expose] public section

/-! Uniform constants at the projective boundary. The reciprocal variable
is used only on neighborhoods of the two points q = 0. -/
namespace MultiplicationBudget.BUniform
open Set Metric PairB PairBBound Filter Topology
noncomputable section

def control (s : Data × ℝ) :=
  max (max 1 ‖x s.1‖)
    (max (max (kBound (byRows s.1 s.2) s.1 s.2) (mBound (byRows s.1 s.2) s.1 s.2))
      (max (kBound (byInput s.1 s.2) s.1 s.2) (mBound (byInput s.1 s.2) s.1 s.2)))

theorem control_continuous : Continuous control := by
  have hx : Continuous (fun s : Data × ℝ => x s.1) := cont_x continuous_fst
  unfold control
  refine Continuous.max (continuous_const.max hx.norm) ?_
  simp only [kBound,mBound,byRows,byInput,fixedRows,fixedInput,reciprocal,baseX,baseZ,weight]
  fun_prop

theorem small_q {z : Data} {t : ℝ} (h : 1/2 ≤ |weight z t|)
    (hs : |2*x z 0*(byRows z t).j| ≤ 1/4) :
    |2*x z 0*(byRows z t).q| ≤ 1/2 := by
  have hp : 0 < |(byRows z t).w| := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) h
  rw [Mixed.q,←mul_div_assoc,abs_div,mul_neg,abs_neg,div_le_iff₀ hp]
  change _ ≤ 1/2 * |weight z t|
  linarith only [hs,h]

theorem just_below {α : Type*} [TopologicalSpace α] (x : α)
    (f : α → ℝ) (hf : Continuous f) (b : ℝ) (hb : f x < b) :
    ∀ᶠ v in 𝓝 x, f v ≤ b :=
  (hf.continuousAt.eventually (gt_mem_nhds hb)).mono (fun _ h => le_of_lt h)

theorem bounds_near (z : Data) :
    ∃ M : ℝ, ∀ᶠ v : Data × ℝ in 𝓝 (z,0), Bounds v.1 v.2 M := by
  let M := control (z,0)+1
  have hm : 1 ≤ M := by
    unfold M
    exact (le_trans (le_max_left ..) (le_max_left ..)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨M,?_⟩
  have hx : Continuous (fun s : Data × ℝ => x s.1) := cont_x continuous_fst
  have h₀ := just_below (z,0) control control_continuous M (lt_add_one _)
  have h₁ := just_below (z,0) (fun s => |s.2|) (by fun_prop) (1/8) (by norm_num)
  have h₂ := just_below (z,0) (fun s => (M+8)*|s.2|) (by fun_prop) (1/8) (by norm_num)
  have h₃ := just_below (z,0) (fun s => |weight s.1 s.2-1|) (by unfold weight; fun_prop)
    (1/2) (by norm_num [weight])
  have h₄ := just_below (z,0) (fun s => |(byRows s.1 s.2).h|)
    (by simp only [byRows,fixedRows,reciprocal]; fun_prop) 1
    (by norm_num [byRows,fixedRows,reciprocal])
  have h₅ := just_below (z,0) (fun s => |(byRows s.1 s.2).j|)
    (by simp only [byRows,fixedRows,reciprocal]; fun_prop) 1
    (by norm_num [byRows,fixedRows,reciprocal])
  have h₆ := just_below (z,0) (fun s => |(byInput s.1 s.2).l|)
    (by simp only [byInput,fixedInput,reciprocal]; fun_prop) (1/4)
    (by norm_num [byInput,fixedInput,reciprocal])
  have h₇ := just_below (z,0) (fun s => |2*x s.1 0*(byRows s.1 s.2).j|)
    (by simp only [byRows,fixedRows,reciprocal]; fun_prop) (1/4)
    (by norm_num [byRows,fixedRows,reciprocal])
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇] with v h ht hb hw hr hj hl hs
  simp only [control,max_le_iff] at h
  have hh : 1/2 ≤ |weight v.1 v.2| := by
    have hn := (abs_le.mp hw).1
    exact le_trans (by linarith only [hn]) (le_abs_self _)
  have hu : |weight v.1 v.2| ≤ 2 := by
    obtain ⟨ha,ha'⟩ := abs_le.mp hw
    rw [abs_le]
    constructor <;> linarith only [ha,ha']
  exact ⟨hm,h.1.2,ht,hb,hh,hu,hr,hj,hl,small_q hh hs,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2⟩

abbrev State := Data × ℝ × ℝ

def Works (v : State) (C : ℝ) :=
  v.2 ∈ circle → cond v.1 v.2.1 v.2.2 →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → rankError v.1 v.2.1 v.2.2 ≤ δ^2 → Repair v.1 δ C

theorem near_reciprocal {z : Data} {p q M δ : ℝ} (hp : 1/2 ≤ |p|)
    (hb : Bounds z (q/p) M) (hc : cond z p q) (hd : 0 < δ) (hs : δ ≤ 1/3)
    (hw : rankError z p q ≤ δ^2) :
    Repair z δ (max 1 (max (Mixed.bound M) (12+16*M))*3) := by
  have hn : p ≠ 0 := abs_pos.mp (by linarith)
  have hp3 : 1/8 ≤ |p|^3 :=
    (show (1:ℝ)/8 = (1/2)^3 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) hp 3)
  have hv : rankError z 1 (q/p) ≤ (3*δ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hp3
      (show 0 ≤ rankError z 1 (q/p) from wedge_nonnegative ..)
    rw [←reciprocal_rank,mul_div_cancel₀ q hn] at h₁
    nlinarith only [h₁,hw,sq_nonneg δ]
  obtain ⟨w,hc',h'⟩ := reciprocal_projection (cond_scale hn hc) hb
    (by positivity : 0 < 3*δ) (by linarith) hv
  exact ⟨w,hc',by rw [mul_assoc]; exact h'⟩

theorem works_near (v : State) (h : v.2 ∈ circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 v, Works u C := by
  by_cases hq : v.2.2 = 0
  · have hp : 1/2 < |v.2.1| := by
      change v.2.1^2 + v.2.2^2 = 1 at h
      rw [hq] at h
      nlinarith [sq_abs v.2.1,abs_nonneg v.2.1]
    have hn : v.2.1 ≠ 0 := abs_pos.mp (by linarith)
    obtain ⟨M,hM⟩ := bounds_near v.1
    let G : State → Data × ℝ := fun u => (u.1,u.2.2/u.2.1)
    have hg : ContinuousAt G v := by unfold G;fun_prop (disch:=exact hn)
    have hu := hg.eventually (show ∀ᶠ t in 𝓝 (G v),Bounds t.1 t.2 M from by
      simpa only [G,hq,zero_div] using hM)
    have h₁ : Continuous (fun u : State => |u.2.1|) := by fun_prop
    have h₂ := h₁.continuousAt.eventually (lt_mem_nhds hp)
    refine ⟨max 1 (max (Mixed.bound M) (12+16*M))*3,by positivity,?_⟩
    filter_upwards [hu,h₂] with u hb hq'
    intro _ hc δ hd hs hw
    exact near_reciprocal (le_of_lt hq') hb hc hd hs hw
  let a := |v.2.2|/2
  have ha : 0 < a := by unfold a; positivity
  have hp : a < |v.2.2| := half_lt_self (abs_pos.mpr hq)
  have h₁ : Continuous (fun u : State => |u.2.2|) := by fun_prop
  have h₂ := h₁.continuousAt.eventually (lt_mem_nhds hp)
  refine ⟨max 1 (a^3)⁻¹,by positivity,?_⟩
  filter_upwards [h₂] with u hu
  intro h' hc δ hd _ hw
  exact finite_projection h' hc hd hw ha (le_of_lt hu)

theorem uniform_circle {K : Set Data} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ u ∈ circle, Works (z,u) C := by
  classical
  let J := K ×ˢ circle
  have hJ : IsCompact J := hK.prod circle_compact
  have hloc (v : J) : ∃ C : ℝ, ∃ U : Set State, IsOpen U ∧ v.val ∈ U ∧
      ∀ y ∈ U, Works y C := by
    obtain ⟨C,_,h⟩ := works_near v.val v.property.2
    obtain ⟨U,hs,ho,hm⟩ := _root_.mem_nhds_iff.mp h
    exact ⟨C,U,ho,hm,fun _ hy => hs hy⟩
  choose c U ho hm hw using hloc
  have hs : J ⊆ ⋃ v : J, U v := fun v hv => mem_iUnion.mpr ⟨⟨v,hv⟩,hm ⟨v,hv⟩⟩
  obtain ⟨s,hs⟩ := hJ.elim_finite_subcover U ho hs
  obtain ⟨B,hB⟩ := (s.finite_toSet.image c).bddAbove
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro z hz v hv
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (show (z,v) ∈ J from ⟨hz,hv⟩))
  obtain ⟨hit,hmem⟩ := mem_iUnion.mp hi
  intro hc hcond δ hd he hh
  exact (hw i _ hmem hc hcond δ hd he hh).mono hd.le
    ((hB (mem_image_of_mem _ hit)).trans (le_max_right ..))

#print axioms control
#print axioms control_continuous
#print axioms small_q
#print axioms just_below
#print axioms bounds_near
#print axioms State
#print axioms Works
#print axioms near_reciprocal
#print axioms works_near
#print axioms uniform_circle
end
end MultiplicationBudget.BUniform
