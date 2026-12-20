module
public import SingleLimit
@[expose] public section

/-! A probe tie at a supporting endpoint is absorbing after the first
nonpositive gate. This also covers the zero limiting hidden vector. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {D : ℕ → Net m} {R : ℕ → Row} {M : ℕ → ℝ} {u : Hidden}

def Generic (L : ℕ) (ε : ℝ) :=
  Ray.supported L ∧ ∀ q ∈ Ray.exceptional L, ε ≠ (q:ℝ)

theorem stable_nonzero {Y : ℕ → ℝ} {b : ℝ} (h : Tendsto Y atTop (𝓝 b)) (hb : b ≠ 0) :
    Stable Y := by
  rcases hb.lt_or_gt with he|he
  · exact .inr ((h.eventually (gt_mem_nhds he)).mono fun _ hn => hn.le)
  · exact .inl (h.eventually (lt_mem_nhds he))

theorem trapped {Y : ℕ → ℝ} (h : ∀ n, Y n ≤ 0 → Y (n+1) ≤ 0) : Stable Y := by
  by_cases hp : ∃ n, Y n ≤ 0
  · obtain ⟨k,hk⟩ := hp
    right
    refine eventually_atTop.2 ⟨k,fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hk
    | succ n _ ih => exact h n ih
  push_neg at hp
  exact .inl (.of_forall hp)

namespace Sole
variable (h : Sole L ε η 1 D j) (v : Regime L ε η)
  (hu : Tendsto (fun n => (D n j).2) atTop (𝓝 u))
include h v hu

theorem cone_displacement (n : ℕ) :
    |u.1-(D n j).2.1| ≤ delta u - delta (D n j).2 := by
  have he := (hu.fst_nhds.sub_const (D n j).2.1).abs
  have hh := (hu.snd_nhds.snd_nhds.sub hu.snd_nhds.fst_nhds).sub_const (delta (D n j).2)
  apply le_of_tendsto_of_tendsto he hh
  filter_upwards [eventually_ge_atTop n] with k hk
  simpa [rows,T,tilt,delta] using ((h.stays v.toValid).distance v.toValid hk).2

theorem supported_bound (hp : gate u (probe L) = 0) (he : off L u) (n : ℕ)
    {i : Datum L} (hi : label i = 1) :
    g (D n j).2 i ≤ coeff i * w L (D n j) := by
  have ha := h.cone_displacement v hu n
  have hc : |1-coeff i| ≤ c i := by
    have hb := bpos L
    linarith only [geom v (Or.inl hi),coeff_pos v i,
      mul_nonneg (abs_nonneg (1-coeff i)) (show 0 ≤ 1/(16*B L) by positivity)]
  have ht := mul_le_mul hc ha (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← abs_mul] at ht
  have he' : gate u (x i) ≤ 0 := he i
  have hi' := tilt_identity v i u
  rw [hp] at hi'
  unfold g w
  linarith only [he',hi',tilt_identity v i (D n j).2,(neg_le_abs _).trans ht]

theorem supported_gate (hp : gate u (probe L) = 0) (he : off L u) :
    Stable (fun n => w L (D n j)) := by
  apply trapped
  intro n hn
  have ha : 0 < (D n j).1 := by simpa [A] using h.pos n
  have hc : pr ε (D n) j L ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => ?_
    have hm : label i = -1 := (dich i).resolve_left fun hl =>
      (mem_live.mp hi).not_ge ((h.supported_bound v hu hp he n hl).trans
        (mul_nonpos_of_nonneg_of_nonpos (coeff_pos v i).le hn))
    rw [hm,mul_neg_one]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (res_pos v.eps v.upper _ _).le) (probe_ip _)
  rw [h.runs n]
  linarith only [hn,gate_delta (ε:=ε) (η:=η) (L:=L) (S:=D n) (j:=j),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg v.pos.le ha.le) hc]

theorem positive_gate (hg : Generic L ε) : Stable (fun n => w L (D n j)) := by
  by_cases hp : gate u (probe L) = 0
  · by_cases he : ∃ i : Datum L, g u i = 0
    · exact h.supported_gate v hu hp (Ray.supporting hg.1 v.eps v.upper hg.2 hp he
        (h.balance_limit v hu))
    push_neg at he
    exact h.fixed_gate v hu rfl he
  · exact stable_nonzero (gate_limit hu (probe L)) hp

omit h v hu in
theorem decides (v : Regime L ε η) (hg : Generic L ε) (hx : Sole L ε η s D j) :
    Decides L D := by
  obtain ⟨u,hu⟩ := (hx.stays v.toValid).hidden_limit v.toValid hx.bounded
  have ht : Tendsto (fun n => (D n j).2) atTop (𝓝 u) := hu
  by_cases he : part ({j}ᶜ) (D 0) (probe L) = 0
  · have hf (n : ℕ) : f (D n) (probe L) = (D n j).1 * max (w L (D n j)) 0 := by
      rw [hx.remainder n,he,add_zero]
      rfl
    rcases signs hx.sign with rfl|rfl
    · have ha (n : ℕ) : 0 < (D n j).1 := by simpa [A] using hx.pos n
      rcases hx.positive_gate v ht hg with hh|hh
      · left
        filter_upwards [hh] with n hn
        rw [hf n]
        exact mul_pos (ha n) (hn.trans_le (le_max_left _ _))
      · right
        filter_upwards [hh] with n hn
        rw [hf n,max_eq_right hn,mul_zero]
    · right
      exact .of_forall fun n => by
        dsimp only
        rw [hf n]
        have h1 : (D n j).1 < 0 := by simpa [A] using hx.pos n
        exact mul_nonpos_of_nonpos_of_nonneg h1.le (le_max_right _ _)
  apply stable_nonzero _ he
  simp_rw [hx.remainder]
  simpa only [zero_add] using (hx.row_zero v ht (probe L)).add_const (part ({j}ᶜ) (D 0) (probe L))

#print axioms decides
end Sole

end MAIS.CoinLine.Mixed.Geometry
