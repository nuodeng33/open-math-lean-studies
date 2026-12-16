import ParityGeneralBound
/-! # Finite-mask analyticity requires no non-tie assumption -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def balanced (L : ℕ) (ε : ℝ) (U : Hidden) :=
  (∑ i : Datum L, weight ε i * label i * max (g U i) 0) = 0

def vectorField (L : ℕ) (ε : ℝ) (S : State) (z : Point) :=
  ∑ i ∈ live L (u S), flow ε S i * ip (x i) z

def maskField (L : ℕ) (ε : ℝ) (F : Finset (Datum L)) (z : Point) :=
  ∑ i ∈ F, weight ε i/2 * label i * ip (x i) z

theorem step_gate (η : ℝ) (S : State) (z : Point) :
    gate (u (update L ε η S)) z = gate (u S) z + η*a S*vectorField L ε S z :=
  full_gate 0 z

theorem g_limit {Y : ℕ → State} {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (i : Datum L) :
    Tendsto (fun n => g (u (Y n)) i) atTop (𝓝 (g U i)) :=
  (show Continuous (fun r => g r i) by unfold g gate; fun_prop).continuousAt.tendsto.comp hu

theorem residual_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (i : Datum L) :
    Tendsto (fun n => Mixed.residual ε (Y n) i) atTop (𝓝 (weight ε i / 2)) := by
  have h := ha.mul ((g_limit hu i).max (tendsto_const_nhds (x := (0:ℝ))))
  have he : Tendsto (fun n => f (Y n) (x i)) atTop (𝓝 0) := by
    simp only [f,Fin.sum_univ_one,term]
    simpa only [zero_mul] using h
  have hd : Tendsto (fun n => 1 + exp (label i * f (Y n) (x i))) atTop (𝓝 2) := by
    simpa only [mul_zero,Real.exp_zero,one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1:ℝ))).add (he.const_mul (label i)).rexp
  exact tendsto_const_nhds.div hd (by norm_num)

theorem read_step (η : ℝ) (S : State) :
    a (update L ε η S) = a S + η * ∑ i : Datum L,
      Mixed.residual ε S i * label i * max (g (u S) i) 0 := by
  change a S + η * (∑ i ∈ live L (u S), Mixed.residual ε S i * label i * g (u S) i) = _
  unfold live MAIS.O8PureMask.active
  rw [sum_filter]
  apply congrArg (fun y => a S + η*y)
  apply sum_congr rfl
  intro i _
  rcases lt_or_ge 0 (g (u S) i) with h|h
  · rw [if_pos h,max_eq_left h.le]
  · rw [if_neg h.not_gt,max_eq_right h,mul_zero]

theorem finite_balance {η : ℝ} (hη : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    {U : Hidden} (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) : balanced L ε U := by
  have lim : Tendsto (fun n => ∑ i : Datum L,
      Mixed.residual ε (Y n) i * label i * max (g (u (Y n)) i) 0) atTop
      (𝓝 (∑ i : Datum L, weight ε i / 2 * label i * max (g U i) 0)) := by
    apply tendsto_finset_sum
    intro i _
    exact ((residual_limit ha hu i).mul_const _).mul ((g_limit hu i).max tendsto_const_nhds)
  have hlim : Tendsto (fun n => a (Y (n+1))) atTop
      (𝓝 (0 + η * ∑ i : Datum L, weight ε i / 2 * label i * max (g U i) 0)) := by
    apply (ha.add (lim.const_mul η)).congr'
    filter_upwards with n
    rw [hy,read_step]
  have hz := tendsto_nhds_unique hlim ((tendsto_add_atTop_iff_nat 1).mpr ha)
  rw [zero_add] at hz
  have h := (mul_eq_zero.mp hz).resolve_left hη.ne'
  unfold balanced
  rw [← mul_eq_zero_iff_left (show (1/2:ℝ) ≠ 0 by norm_num), Finset.mul_sum]
  apply Eq.trans _ h
  apply sum_congr rfl
  intro i _
  ring

theorem pointwise_flux (hp : Epsilon ε) {S : State} (ha : 0 < a S) {i : Datum L} (hi : i ∈ live L (u S)) :
    Mixed.residual ε S i * label i * ip (x i) (probe L) <
    weight ε i / 2 * label i * ip (x i) (probe L) := by
  have hip : 0 < ip (x i) (probe L) := by
    rw [probe_pair]; simp only [ip,x]; positivity
  apply mul_lt_mul_of_pos_right _ hip
  have hw := weight_pos hp.1 hp.2 i
  have hf : 0 < f S (x i) := by
    rw [f,Fin.sum_univ_one]
    exact mul_pos ha ((mem_live.mp hi).trans_le (le_max_left _ _))
  unfold Mixed.residual label
  split
  · rw [one_mul,mul_one,mul_one]
    apply div_lt_div_of_pos_left hw (by norm_num)
    linarith [Real.one_lt_exp_iff.mpr hf]
  · rw [neg_one_mul,mul_neg_one,mul_neg_one,neg_lt_neg_iff]
    apply div_lt_div_of_pos_left hw (by positivity)
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hf)]


theorem probe_iff {S : State} (ha : 0 < a S) :
    0 < f S (probe L) ↔ 0 < w L S := by
  rw [f,Fin.sum_univ_one]
  change 0 < a S * max (w L S) 0 ↔ _
  rw [mul_pos_iff_of_pos_left ha]
  simp

theorem probe_slope (hp : Epsilon ε) {S : State} (ha : 0 < a S)
    (hl : (live L (u S)).Nonempty) :
    vectorField L ε S (probe L) < maskField L ε (live L (u S)) (probe L) :=
  sum_lt_sum_of_nonempty hl (fun i hi => pointwise_flux hp ha hi)

theorem convergence_on_mask {Y : ℕ → State} {U : Hidden} {F : Finset (Datum L)}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (z : Point) :
    Tendsto (fun n => ∑ i ∈ F, flow ε (Y n) i * ip (x i) z)
       atTop (𝓝 (maskField L ε F z)) := by
  apply tendsto_finset_sum
  intro i _
  exact ((residual_limit (ε:=ε) ha hu i).mul_const _).mul_const _

theorem one_way {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n))
    (hs : (∀ᶠ n in atTop, 0 ≤ vectorField L ε (Y n) (probe L)) ∨
          (∀ᶠ n in atTop, w L (Y n) ≤ 0 → vectorField L ε (Y n) (probe L) ≤ 0)) : Fixed L Y := by
  rcases hs with hp|hn
  · apply sign_persistence
    filter_upwards [hp] with n h
    rw [probe_iff (ha n),probe_iff (ha (n+1)), hy n]
    unfold w
    rw [step_gate]
    intro hh
    exact add_pos_of_pos_of_nonneg hh (mul_nonneg (mul_pos he (ha n)).le h)
  · have hz : ∀ᶠ n in atTop, (¬0 < f (Y n) (probe L)) → ¬0 < f (Y (n+1)) (probe L) := by
      filter_upwards [hn] with n h
      rw [probe_iff (ha n),probe_iff (ha (n+1)),not_lt,not_lt]
      intro hh
      rw [w,hy n,step_gate]
      exact add_nonpos hh (mul_nonpos_of_nonneg_of_nonpos (mul_pos he (ha n)).le (h hh))
    exact (sign_persistence hz).elim Or.inr (fun h => Or.inl (h.mono fun _ hi => not_not.mp hi))

theorem fixed_mask (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State}
    (hy : motion L ε η Y) {U : Hidden} {F : Finset (Datum L)} (hl : F.Nonempty)
    (ha : ∀ n, 0 < a (Y n)) (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hf : ∀ᶠ n in atTop, live L (u (Y n)) = F) :
    Fixed L Y := by
  apply one_way he hy ha
  rcases le_or_gt (maskField L ε F (probe L)) 0 with h|h
  · right
    filter_upwards [hf] with n hn _
    exact ((probe_slope hp (ha n) (hn.symm ▸ hl)).le).trans (hn.symm ▸ h)
  · left
    have hh := convergence_on_mask (ε:=ε) (F:=F) hz hu (probe L)
    filter_upwards [hf,hh.eventually (lt_mem_nhds h)] with n hn he'
    simpa only [vectorField,hn] using he'.le

#print axioms finite_balance
#print axioms fixed_mask


end MAIS.CoinLine.ParityGeneral
