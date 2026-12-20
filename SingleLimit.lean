module
public import SingleShape
public import RayLink
@[expose] public section

/-! Balance of the actual continuous weighted ReLU limit and a direct
fixed-mask argument using the sign of the *unmasked* residual slack. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {D : ℕ → Net m} {R : ℕ → Row} {M : ℕ → ℝ} {u : Hidden}

theorem gate_limit (hu : Tendsto (fun n => (D n j).2) atTop (𝓝 u)) (x : Point) :
    Tendsto (fun n => gate (D n j).2 x) atTop (𝓝 (gate u x)) :=
  (hu.fst_nhds.add (hu.snd_nhds.fst_nhds.mul_const x.1)).add (hu.snd_nhds.snd_nhds.mul_const x.2)

theorem full_rd (L : ℕ) (ε : ℝ) (S : Net m) (j : Fin m) :
    rd ε S j L = ∑ i : Datum L, residual ε S i * label i * max (g (S j).2 i) 0 := by
  calc
    _ = ∑ i ∈ live L (S j).2, residual ε S i * label i * max (g (S j).2 i) 0 := by
      exact Finset.sum_congr rfl fun i hi => by rw [max_eq_left (mem_live.mp hi).le]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [max_eq_right (le_of_not_gt (fun hp => hi (mem_live.mpr hp))),mul_zero]

theorem anti_verdict {Y : ℕ → ℝ} (h : ∀ᶠ n in atTop, Y (n+1) ≤ Y n) :
    Stable Y := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  by_cases hp : ∃ n, k ≤ n ∧ Y n ≤ 0
  · obtain ⟨n,hn,hp⟩ := hp
    right
    refine eventually_atTop.2 ⟨n,fun i hi => le_trans ?_ hp⟩
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (hk i (hn.trans hi)).trans ih
  push_neg at hp
  exact .inl (eventually_atTop.2 ⟨k,hp⟩)

namespace Sole

variable (h : Sole L ε η s D j)
  (v : Regime L ε η) (hu : Tendsto (fun n => (D n j).2) atTop (𝓝 u))
include h v hu

theorem row_zero (x : Point) :
    Tendsto (fun n => P (D n j) x) atTop (𝓝 0) := by
  simpa [P] using (h.extinction v).mul ((gate_limit hu x).max (tendsto_const_nhds (x:=(0:ℝ))))

theorem residual_limit (i : Datum L) :
    Tendsto (fun n => residual ε (D n) i) atTop (𝓝 (weight ε i / 2)) := by
  have hf : Tendsto (fun n => f (D n) (x i)) atTop (𝓝 0) := by
    simp_rw [h.train_eq]
    exact h.row_zero v hu _
  have he := ((hf.const_mul (label i)).rexp.const_add 1)
  have hd := (tendsto_const_nhds (x:=weight ε i)).div he (by positivity)
  have hfun : ((fun _ : ℕ => weight ε i) /
      (fun n => 1 + Real.exp (label i * f (D n) (x i)))) =
      (fun n => residual ε (D n) i) := by funext n; rfl
  simpa only [hfun, mul_zero, Real.exp_zero, show (1:ℝ)+1=2 by norm_num] using hd

theorem balance_limit : Ray.balance L ε u = 0 := by
  have ht := h.extinction v
  have hz : Tendsto (fun n => rd ε (D n) j L) atTop (𝓝 0) := by
    have he := ((ht.comp (tendsto_add_atTop_nat 1)).sub ht).div_const η
    rw [sub_self,zero_div] at he
    refine he.congr' (.of_forall fun n => ?_)
    change ((D (n+1) j).1 - (D n j).1)/η = _
    rw [h.runs n,read_delta,mul_div_cancel_left₀ _ v.pos.ne']
  have hh : Tendsto (fun n => rd ε (D n) j L) atTop (𝓝 (Ray.balance L ε u/2)) := by
    simp_rw [full_rd]
    rw [Ray.balance,Finset.sum_div]
    apply tendsto_finsetSum
    intro i _
    rw [show weight ε i * label i * max (g u i) 0 /2 =
        weight ε i/2 * label i * max (g u i) 0 by ring]
    exact ((h.residual_limit v hu i).mul_const (label i)).mul
      ((gate_limit hu (x i)).max tendsto_const_nhds)
  linarith only [tendsto_nhds_unique hh hz]

omit h v in
theorem fixed_mask (hx : ∀ i : Datum L, g u i ≠ 0) :
    ∀ᶠ n in atTop, live L (D n j).2 = live L u := by
  have hx' : ∀ᶠ n in atTop, ∀ i : Datum L, i ∈ live L (D n j).2 ↔ i ∈ live L u := by
    apply eventually_all.2
    intro i
    simp only [mem_live]
    have ht : Tendsto (fun n => g (D n j).2 i) atTop (𝓝 (g u i)) := gate_limit hu _
    rcases (hx i).lt_or_gt with hp|hp
    · filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
      exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge hp.le)
    · filter_upwards [ht.eventually (lt_mem_nhds hp)] with n hn
      exact iff_of_true hn hp
  exact hx'.mono fun _ hh => Finset.ext hh

omit hu in
theorem residual_slack (hs : s = 1) (n : ℕ) {i : Datum L}
    (_hi : i ∈ live L (D n j).2) :
    residual ε (D n) i * label i ≤ weight ε i /2 * label i := by
  have ha : 0 < (D n j).1 := by simpa [A,hs] using h.pos n
  have hm : 0 ≤ f (D n) (x i) := by
    rw [h.train_eq]
    exact mul_nonneg ha.le (le_max_right _ _)
  have hw := (weight_pos v.eps v.upper i).le
  rw [residual]
  rcases dich i with he|he
  · rw [he,one_mul,mul_one,mul_one]
    exact div_le_div_of_nonneg_left hw (by norm_num)
      (by linarith only [Real.one_le_exp_iff.mpr hm])
  · rw [he,mul_neg_one,mul_neg_one,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hw (by positivity)
      (by linarith only [Real.exp_le_one_iff.mpr (show -1*f (D n) (x i) ≤ 0 by linarith)])

theorem fixed_gate (hs : s = 1) (hx : ∀ i : Datum L, g u i ≠ 0) :
    Stable (fun n => w L (D n j)) := by
  let c := ∑ i ∈ live L u, weight ε i /2 * label i * ip (x i) (probe L)
  have he := fixed_mask hu hx
  have hf : Tendsto (fun n => pr ε (D n) j L) atTop (𝓝 c) := by
    have hh : Tendsto (fun n => ∑ i ∈ live L u,
        residual ε (D n) i * label i * ip (x i) (probe L)) atTop (𝓝 c) :=
      tendsto_finsetSum _ fun i _ =>
        ((h.residual_limit v hu i).mul_const _).mul_const _
    refine hh.congr' (he.mono ?_)
    intro n hn
    simp only [pr,hn]
  have ha (n : ℕ) : 0 ≤ η*(D n j).1 := mul_nonneg v.pos.le (by simpa [A,hs] using (h.pos n).le)
  rcases le_or_gt c 0 with hc|hc
  · apply anti_verdict
    filter_upwards [he] with n hn
    have hp : pr ε (D n) j L ≤ c := by
      unfold c pr
      rw [←hn]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (h.residual_slack v hs n hi) (probe_ip i)
    rw [h.runs n,←sub_nonpos,gate_delta]
    exact mul_nonpos_of_nonneg_of_nonpos (ha n) (hp.trans hc)
  · apply mono_verdict
    filter_upwards [hf.eventually (lt_mem_nhds hc)] with n hn
    rw [h.runs n,←sub_nonneg,gate_delta]
    exact mul_nonneg (ha n) hn.le

#print axioms fixed_gate
#print axioms balance_limit
end Sole

end MAIS.CoinLine.Mixed.Geometry
