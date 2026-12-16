import ParityCluster
/-! Control just the scalar projection onto the cluster point itself.
    No minimality of its tie set or common limiting mask is required. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real Set
open scoped Topology

def dot (U V : Hidden) := U.1*V.1 + U.2.1*V.2.1 + U.2.2*V.2.2
def coef (U : Hidden) := ∑ i : Site, weight eps i * (|g U i|+1)^2
def Near (U V : Hidden) :=
  ∀ i : Site, |g V i| ≤ |g U i| + 1 ∧
    (if 0 < g V i then g U i else 0) = max (g U i) 0

theorem coef_pos (U : Hidden) : 0 ≤ coef U :=
  sum_nonneg fun i _ => mul_nonneg (weight_pos input.2.2.1 input.2.2.2.1.le i).le (sq_nonneg _)

theorem near_nhds (U : Hidden) : ∀ᶠ V in 𝓝 U, Near U V := by
  apply eventually_all.mpr
  intro i
  have hc : Tendsto (fun V : Hidden => g V i) (𝓝 U) (𝓝 (g U i)) :=
    (show Continuous (fun V => g V i) by unfold g gate; fun_prop).tendsto U
  apply Eventually.and (hc.abs.eventually (ge_mem_nhds (by linarith : |g U i| < |g U i|+1)))
  rcases lt_trichotomy (g U i) 0 with h|h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with V hv
    rw [if_neg (not_lt.mpr (le_of_lt hv)),max_eq_right h.le]
  · exact Eventually.of_forall fun V => by simp only [h,ite_self,max_self]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with V hv
    rw [if_pos hv,max_eq_left h.le]

theorem project_step (U : Hidden) (η : ℝ) (S : State) (h : Near U (u S)) :
    dot U (u (update L eps η S)) - dot U (u S) =
      η * a S * ∑ i : Site, flow S i * max (g U i) 0 := by
  let I := live L (u S)
  let D0 := ∑ i ∈ I, flow S i
  let D1 := ∑ i ∈ I, flow S i * (p i:ℝ)
  let D2 := ∑ i ∈ I, flow S i * (c i:ℝ)
  have h1 : (∑ i : Site, flow S i * max (g U i) 0) = ∑ i ∈ I, flow S i * g U i := by
    unfold I live MAIS.O8PureMask.active
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [← (h i).2,mul_ite,mul_zero]
  have h2 : (∑ i ∈ I, flow S i * g U i) = U.1*D0 + U.2.1*D1 + U.2.2*D2 := by
    unfold D0 D1 D2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [g,gate,x]
    ring
  rw [h1,h2]
  change U.1*((u S).1+η*a S*D0) + U.2.1*((u S).2.1+η*a S*D1) +
    U.2.2*((u S).2.2+η*a S*D2) - dot U (u S) = _
  unfold dot
  ring

theorem projection_item {U : Hidden} {S : State} (h : Near U (u S)) (i : Site) :
    |flow S i * max (g U i) 0 - weight eps i * label i * max (g U i) 0/2| ≤
      |a S| * (weight eps i * (|g U i|+1)^2) := by
  let z := label i * f S (x i)
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  have hz : |z| ≤ |a S| * (|g U i|+1) := by
    have hf : z = label i * (a S * max (g (u S) i) 0) := by
      unfold z; rw [f,Fin.sum_univ_one];rfl
    rw [hf,abs_mul,abs_label,one_mul,abs_mul,abs_of_nonneg (le_max_right (g (u S) i) (0:ℝ))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((le_abs_self _).trans (h i).1) (by positivity)) (abs_nonneg _)
  have he : flow S i * max (g U i) 0 - weight eps i * label i * max (g U i) 0/2 =
      weight eps i * (1/(1+exp z)-1/2) * label i * max (g U i) 0 := by
    unfold flow Mixed.residual z
    ring
  rw [he,abs_mul,abs_mul,abs_mul,abs_label,abs_of_pos hw,
    abs_of_nonneg (le_max_right (g U i) (0:ℝ)),mul_one]
  have hc : max (g U i) 0 ≤ |g U i|+1 :=
    max_le (by linarith [le_abs_self (g U i)]) (by positivity)
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ((scalar_error _).trans hz) hw.le)
    hc (le_max_right _ _) (by positivity))
  exact le_of_eq (by ring)

theorem projection_bound {U : Hidden} (hb : balanced U) {η : ℝ} (he : 0 < η)
    {S : State} (h : Near U (u S)) :
    |dot U (u (update L eps η S)) - dot U (u S)| ≤ η * coef U * (a S)^2 := by
  have h0 : (∑ i : Site, weight eps i * label i * max (g U i) 0 / 2) = 0 := by
    rw [← Finset.sum_div]
    unfold balanced at hb
    rw [hb,zero_div]
  rw [project_step U _ _ h,abs_mul,abs_mul,abs_of_pos he]
  have h1 : |∑ i : Site, flow S i * max (g U i) 0| ≤ |a S| * coef U := by
    have hh := sum_le_sum (s:=univ) (fun (i : Site) _ => projection_item h i)
    have hc := (abs_sum_le_sum_abs _ _).trans hh
    rw [sum_sub_distrib,h0,sub_zero,← mul_sum] at hc
    exact hc
  apply le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg he.le (abs_nonneg (a S))))
  rw [← sq_abs (a S)]
  exact le_of_eq (by ring)

end MAIS.CoinLine.Parity
