import ParityLogit

/-! A fixed quadratic penalty (independent of the step size after it
    has been chosen), with no differentiability assertion at ReLU ties. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def inputZ (S : State) (i : Site) := label i * max (g (u S) i) 0
def score (b : ℝ) (S : State) := ∑ i : Site, weight eps i*gain (b*inputZ S i)
def slopeB (b : ℝ) (S : State) := ∑ i : Site, weight eps i*decay (b*inputZ S i)*inputZ S i

theorem β_eq (S : State) (i : Site) : β S i = weight eps i * decay (a S*inputZ S i) := by
  have h : label i*f S (x i)=a S*inputZ S i := by
    rw [f,Fin.sum_univ_one]
    change label i*(a S*max (g (u S) i) 0)=a S*inputZ S i
    rw [inputZ,mul_left_comm]
  unfold β Mixed.residual
  rw [h,decay,mul_one_div]

theorem slopeB_eq (S : State) : slopeB (a S) S = G S := by
  unfold G live MAIS.O8PureMask.active
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [←β_eq]
  change β S i * (label i * max (g (u S) i) 0) =
    if 0 < g (u S) i then β S i * label i * g (u S) i else 0
  split <;> next h =>
    first | rw [max_eq_left (le_of_lt h),mul_assoc]
          | rw [max_eq_right (le_of_not_gt h),mul_zero,mul_zero]

theorem score_zero (S : State) : score 0 S = 0 := by simp [score,gain_zero]
theorem score_top (b : ℝ) (S : State) : score b S ≤ 1 := by
  rw [←total_weight (by decide : 0<L) eps]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right
    (weight_pos input.2.2.1 input.2.2.2.1.le i).le (gain_top _)

theorem tangent_b (S : State) (r t : ℝ) :
    score t S - score r S ≤ slopeB r S * (t-r) := by
  unfold score slopeB
  rw [←sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left
    (gain_tangent (r*inputZ S i) (t*inputZ S i))
    (weight_pos input.2.2.1 input.2.2.2.1.le i).le]

theorem slopeB_anti (S : State) : Antitone (fun b => slopeB b S) := by
  intro r t h
  rcases h.eq_or_lt with e|h'
  · rw [e]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h')
  linarith only [tangent_b S r t,tangent_b S t r]

def Anchored (k : ℝ) (S : State) (b : ℝ) := slopeB b S=k*(b-a S)

private theorem mid {F : ℝ → ℝ} (hf : Continuous F) {x y : ℝ} (h : x ≤ y)
    (h0 : F y ≤ 0) (h1 : 0 ≤ F x) : ∃ b, F b = 0 := by
  obtain ⟨b,_,hb⟩ := intermediate_value_Icc' h hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F y) (F x) from ⟨h0,h1⟩)
  exact ⟨b,hb⟩

attribute [local irreducible] slopeB
theorem anchor_exists {k : ℝ} (hk : 0 < k) (S : State) : ∃ b, Anchored k S b := by
  let F := fun b => slopeB b S-k*(b-a S)
  have hf : Continuous F := by
    have dc : Continuous decay := continuous_iff_continuousAt.mpr fun x => (decay_deriv x).continuousAt
    unfold F slopeB
    apply Continuous.sub
    · apply continuous_finset_sum
      intro i _
      exact (continuous_const.mul (dc.comp (continuous_id.mul continuous_const))).mul continuous_const
    · fun_prop
  let c := a S+slopeB (a S) S/k
  have he : F c=slopeB c S - slopeB (a S) S := by
    dsimp only [F]
    rw [show c-a S=slopeB (a S) S/k by unfold c;ring,mul_div_cancel₀ _ hk.ne']
  have ha : F (a S) = slopeB (a S) S := by simp [F]
  rcases le_total 0 (slopeB (a S) S) with h|h
  · have h0 : a S ≤ c := le_add_of_nonneg_right (div_nonneg h hk.le)
    have h1 : F c ≤ 0 := by rw [he];exact sub_nonpos.mpr (slopeB_anti S h0)
    obtain ⟨b,_,hb⟩ := intermediate_value_Icc' h0 hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (F c) (F (a S)) from ⟨h1,by rw [ha];exact h⟩)
    exact ⟨b,sub_eq_zero.mp hb⟩
  · have h0 : c ≤ a S := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h hk.le)
    have h1 : 0 ≤ F c := by rw [he];exact sub_nonneg.mpr (slopeB_anti S h0)
    obtain ⟨b,hb⟩ := mid (F:=F) (x:=c) (y:=a S) hf h0 (ha.trans_le h) h1
    exact ⟨b,sub_eq_zero.mp hb⟩

variable {k b : ℝ} {S : State}

theorem Anchored.near (hb : Anchored k S b) (hk : 0 < k) :
    0 ≤ G S*(b-a S) ∧ k*|b-a S| ≤ |G S| := by
  unfold Anchored at hb
  rw [←slopeB_eq]
  rcases le_total (a S) b with h|h
  · have hd := slopeB_anti S h
    have hq : 0 ≤ slopeB (a S) S := (mul_nonneg hk.le (sub_nonneg.mpr h)).trans (hb ▸ hd)
    rw [abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨mul_nonneg hq (sub_nonneg.mpr h),hb ▸ hd⟩
  · have hd := slopeB_anti S h
    have hq : slopeB (a S) S ≤ 0 :=
      hd.trans (hb.trans_le (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h)))
    rw [abs_of_nonpos hq,abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hq (sub_nonpos.mpr h),by linarith⟩

def envAt (k b : ℝ) (S : State) := score b S-k/2*(b-a S)^2
theorem Anchored.maximal (hb : Anchored k S b) (hk : 0 < k) (t : ℝ) :
    envAt k t S ≤ envAt k b S := by
  have hv := tangent_b S b t
  rw [show slopeB b S=_ from hb] at hv
  unfold envAt
  linarith [mul_nonneg hk.le (sq_nonneg (t-b))]

def anchor {k : ℝ} (hk : 0 < k) (S : State) := (anchor_exists hk S).choose
def env {k : ℝ} (hk : 0 < k) (S : State) := envAt k (anchor hk S) S
theorem anchor_ok (hk : 0 < k) (S : State) : Anchored k S (anchor hk S) :=
  (anchor_exists hk S).choose_spec
theorem env_bounds (hk : 0 < k) (S : State) : -k/2*(a S)^2 ≤ env hk S ∧ env hk S ≤ 1 := by
  let r := anchor hk S
  have hh := (anchor_ok hk S).maximal hk 0
  change -k/2*(a S)^2 ≤ envAt k r S ∧ envAt k r S ≤ _
  change envAt k 0 S ≤ envAt k r S at hh
  unfold envAt at hh ⊢
  rw [score_zero] at hh
  constructor <;> linarith [score_top r S,mul_nonneg hk.le (sq_nonneg (r-a S))]

end MAIS.CoinLine.Parity
