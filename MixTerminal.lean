module
public import Temperate
@[expose] public section

/-! Eventual constancy of the strict probe indicator, including arbitrary
bounded offsets, zero at the probe and infinitely switching masks. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {z μ ω : ℝ} {a : Datum L}
variable {D : ℕ → Net m} {K : Finset (Fin m)} {σ : Fin m → ℝ} {C : ℝ}

def Stable (Y : ℕ → ℝ) :=
  (∀ᶠ n in atTop, 0 < Y n) ∨ (∀ᶠ n in atTop, Y n ≤ 0)
def Decides (L : ℕ) (D : ℕ → Net m) := Stable (fun n => f (D n) (probe L))

theorem mono_verdict {Y : ℕ → ℝ} (h : ∀ᶠ n in atTop, Y n ≤ Y (n+1)) :
    Stable Y := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  by_cases hp : ∃ n, k ≤ n ∧ 0 < Y n
  · obtain ⟨n,hn,hp⟩ := hp
    left
    refine eventually_atTop.2 ⟨n,fun i hi => hp.trans_le ?_⟩
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (hk i (hn.trans hi))
  push_neg at hp
  exact .inr (eventually_atTop.2 ⟨k,hp⟩)

theorem probe_ip (i : Datum L) : 0 ≤ ip (x i) (probe L) := by
  simp only [x,probe,ip]
  positivity

theorem no_minus (v : Regime L ε η)
    (h : ∀ i ∈ live L (S j).2, label i = 1) :
    Q L (S j) ≤ Q L (update L ε η S j) := by
  have hr : 0 ≤ rd ε S j L := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [h _ hi,mul_one]
    exact mul_nonneg (res_pos v.eps v.upper S i).le (mem_live.mp hi).le
  have hp : 0 ≤ pr ε S j L := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [h _ hi,mul_one]
    exact mul_nonneg (res_pos v.eps v.upper S i).le (probe_ip _)
  let r := update L ε η S j
  have ha : (S j).1 ≤ r.1 := by
    unfold r
    linarith only [read_delta (η:=η) (ε:=ε) (L:=L) (S:=S) (j:=j),mul_nonneg v.pos.le hr]
  have hw : w L r-w L (S j) = η*(S j).1*pr ε S j L := gate_delta
  change (S j).1 * max (w L (S j)) 0 ≤ r.1 * max (w L r) 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (le_max_right (w L r) 0))
  rcases le_total 0 (S j).1 with he|he
  · apply mul_le_mul_of_nonneg_left _ he
    exact max_le_max (by linarith only [hw,mul_nonneg (mul_nonneg v.pos.le he) hp]) le_rfl
  · apply mul_le_mul_of_nonpos_left _ he
    exact max_le_max (by linarith only [hw,mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos v.pos.le he) hp]) le_rfl

theorem bounded_sum
    (h : ∀ j ∈ K, Quiet L (rows D j) (masses L ε D j)) :
    ∃ C, ∀ n x, norm₂ (point x) ≤ B L → |part K (D n) x| ≤ C := by
  have hh : ∀ j : Fin m, ∃ c, j ∈ K → ∀ n x, norm₂ (point x) ≤ B L → |P (D n j) x| ≤ c := by
    intro j
    by_cases hj : j ∈ K
    · obtain ⟨c,hc⟩ := (h j hj).bounds
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun he => (hj he).elim⟩
  choose c hc using hh
  exact ⟨∑ j ∈ K,c j,fun n x hx =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hc j hj n x hx)⟩

theorem Quiet.only_plus (v : Regime L ε η)
    (h : Quiet L (rows D j) (masses L ε D j))
    (hl : ∀ᶠ n in atTop, ∀ i : Datum L, -C ≤ f (D n) (x i)) :
    ∀ᶠ n in atTop, ∀ i ∈ live L (D n j).2, label i = 1 := by
  have hh : 0 < minWeight L ε / (1+Real.exp C) := by
    have hp := v.eps
    have hL : (0:ℝ) < L := by exact_mod_cast v.length
    unfold minWeight
    positivity
  filter_upwards [hl,h.vanish.eventually (gt_mem_nhds hh)] with n hn hw
  intro i hi
  refine (dich i).resolve_right fun hs => ?_
  have he : minWeight L ε / (1+Real.exp C) ≤ residual ε (D n) i := by
    rw [residual,hs]
    exact div_le_div₀ (weight_pos v.eps v.upper i).le (weight_lb v.upper i) (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (by linarith only [hn i])) _)
  exact hw.not_ge (he.trans (Finset.single_le_sum (f:=residual ε (D n))
    (fun i _ => (res_pos v.eps v.upper _ i).le) hi))

theorem split_decides (d : Runs L ε η D) (v : Regime L ε η)
    (b : Blaze L σ K D) (h : ∀ j ∈ Kᶜ, Quiet L (rows D j) (masses L ε D j)) :
    Decides L D := by
  obtain ⟨ω,μ,z,a,rate⟩ := get_rate v
  obtain ⟨C,hc⟩ := bounded_sum h
  have ho : ∀ᶠ n in atTop, offset L K (D n) C :=
    .of_forall fun n i => (abs_le.mp (hc n _ (point_length i))).1
  by_cases hn : ∃ j ∈ K, σ j = -1
  · right
    filter_upwards [(b.negative rate d ho hn).eventually (eventually_le_atBot (-C))] with n hh
    rw [split_f (D n) K]
    unfold F at hh
    linarith only [hh,(abs_le.mp (hc n _ (probe_size v))).2]
  have hp : ∀ j ∈ K, σ j = 1 := fun j hj =>
    (signs (b.lit_tail.exists.choose_spec j hj).sign).resolve_right (fun hx => hn ⟨j,hj,hx⟩)
  have he := b.positive rate d ho hp
  have hl : ∀ᶠ n in atTop, ∀ i : Datum L, -C ≤ f (D n) (x i) := by
    filter_upwards [ho,b.lit_tail] with n h1 h2
    intro i
    rw [split_f (D n) K]
    linarith only [h1 i,h2.nonnegative hp (x i)]
  have hq : ∀ᶠ n in atTop, ∀ j ∈ Kᶜ, ∀ i ∈ live L (D n j).2, label i = 1 :=
    (eventually_all_finset _).2 fun j hj => Quiet.only_plus v (h j hj) hl
  apply mono_verdict
  filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he,hq] with n h1 h2 h3
  have h2' : F L K (D (n+1)) = 0 := h2
  unfold F at h1 h2'
  rw [split_f (D n) K,split_f (D (n+1)) K,h1,h2',zero_add,zero_add,d n]
  exact Finset.sum_le_sum fun j hj => no_minus v (h3 j hj)

theorem partition_decides (d : Runs L ε η D) (v : Regime L ε η)
    (h : ∀ j, Quiet L (rows D j) (masses L ε D j) ∨ ∃ s, Fast L ε η s D j) :
    Decides L D := by
  classical
  let K := Finset.univ.filter fun j => ∃ s, Fast L ε η s D j
  have he : ∀ j, ∃ s, j ∈ K → Fast L ε η s D j := by
    intro j
    by_cases hj : j ∈ K
    · obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1,fun h1 => (hj h1).elim⟩
  choose σ hσ using he
  have b : Blaze L σ K D := ⟨fun j hj => (hσ j hj).2,
    (eventually_all_finset _).2 fun j hj => (hσ j hj).ready v d⟩
  apply split_decides d v b
  intro j hj
  exact (h j).resolve_right (fun hx => Finset.mem_compl.mp hj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))

theorem classified_decides (v : Regime 4 ε η) (h : ∀ j, S j ∈ classified) :
    Decides 4 (evolve 4 ε η S) :=
  partition_decides (fun _ => rfl) v (fun j => dynamical_row v (h j))

#print axioms classified_decides

end MAIS.CoinLine.Mixed.Geometry
