module
public import Temperate
@[expose] public section

/-! A single W row amid an otherwise unrestricted mixed network. This
does not impose the whole-network F hypothesis of the Gaussian tail. -/
open MAIS.O8PureMask
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}

variable {p : Shape L}

theorem active_bound (h : Tracks p (S j)) (v : Valid L ε η) {i : Datum L}
    (hi : i ∈ live L (S j).2) :
    η*p.δ * ctrl L ε S j ≤ g (S j).2 i - g (update L ε η S j).2 i := by
  unfold g
  rw [h.preactivation]
  unfold nextGate
  rw [sub_sub_cancel]
  apply mul_le_mul (mul_le_mul_of_nonneg_left (h.active hi).2.le v.pos.le) _
    (ctrl_nn v _ _) (mul_nonneg v.pos.le h.1.le)
  exact Finset.sum_le_sum fun k _ =>
    le_mul_of_one_le_right (res_pos v.eps v.upper _ _).le (x_ip k i)

theorem A_falls (h : Tracks p (S j)) (v : Valid L ε η) :
    Antitone (fun n => A (-p.y) (evolve L ε η S n j)) := by
  apply antitone_nat_of_succ_le
  intro n
  change -p.y * (update L ε η (evolve L ε η S n) j).1 ≤ _
  rw [(h.all v n).readout]
  exact sub_le_self _ (mul_nonneg v.pos.le (Finset.sum_nonneg
    fun i hi => mul_nonneg (res_pos v.eps v.upper _ _).le (mem_live.mp hi).le))

theorem live_gate_anti (h : Tracks p (S j)) (v : Valid L ε η) (i : Datum L) :
    Antitone (fun n => g (evolve L ε η S n j).2 i) :=
  antitone_nat_of_succ_le fun n => (h.all v n).gate_noninc v
    (w:=x i) (fun k => (x_ip_pos k i).le)

theorem pure_persistent (h : Tracks p (S j)) (v : Valid L ε η) {i : Datum L}
    (hi : ∀ n, 0 < g (evolve L ε η S n j).2 i) :
    Summable (fun n => ctrl L ε (evolve L ε η S n) j) ∧
    Summable (fun n => norm₂ ((evolve L ε η S (n+1) j).2 - (evolve L ε η S n j).2)) ∧
    Antitone (fun n => A (-p.y) (evolve L ε η S n j)) ∧
    ∀ n, p.δ < A (-p.y) (evolve L ε η S n j) := by
  have hA := A_falls h v
  have h1 (n : ℕ) : p.δ < A (-p.y) (evolve L ε η S n j) :=
    ((h.all v n).active (mem_live.mpr (hi n))).2
  have hc : Summable (fun n => ctrl L ε (evolve L ε η S n) j) := by
    apply summable_of_sum_range_le (fun n => ctrl_nn v _ _)
      (c:=g (S j).2 i/(η*p.δ))
    intro n
    rw [le_div_iff₀ (mul_pos v.pos p.gap),mul_comm]
    have ht (k : ℕ) : η*p.δ * (∑ r ∈ Finset.range k, ctrl L ε (evolve L ε η S r) j) ≤
        g (S j).2 i - g (evolve L ε η S k j).2 i := by
      induction k with
      | zero => simp [evolve]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hh : η*p.δ * ctrl L ε (evolve L ε η S k) j ≤
            g (evolve L ε η S k j).2 i - g (evolve L ε η S (k+1) j).2 i :=
          active_bound (h.all v k) v (mem_live.mpr (hi k))
        linarith only [hh,ih]
    exact (ht n).trans (sub_le_self _ (hi n).le)
  refine ⟨hc,?_,hA,h1⟩
  apply Summable.of_nonneg_of_le (fun _ => n2 _) _
    (hc.mul_left (η * B L * A (-p.y) (S j)))
  intro n
  have hm := motion v (show (-p.y)^2 = 1 by rw [neg_sq,p.sign])
    (show 0 < A (-p.y) (evolve L ε η S n j) from (h.all v n).1)
  exact hm.hidden.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hA (Nat.zero_le n)) (mul_nonneg v.pos.le (bpos L).le)) (ctrl_nn v _ _))

theorem pure_finite (h : Tracks p (S j)) (v : Valid L ε η)
    (hl : ∃ c, 0 < c ∧ ∀ n, ∀ i ∈ live L (evolve L ε η S n j).2,
      c ≤ residual ε (evolve L ε η S n) i) :
    ∀ᶠ n in atTop, off L (evolve L ε η S n j).2 := by
  obtain ⟨c,hc,hc'⟩ := hl
  unfold off
  apply eventually_all.2
  intro i
  by_cases he : ∃ n, g (evolve L ε η S n j).2 i ≤ 0
  · obtain ⟨n,hn⟩ := he
    exact (eventually_ge_atTop n).mono fun k hk => (live_gate_anti h v i hk).trans hn
  push_neg at he
  obtain ⟨n,hn⟩ := ((pure_persistent h v he).1.tendsto_atTop_zero.eventually
    (gt_mem_nhds hc)).exists
  have hi := mem_live.mpr (he n)
  exact (hn.not_ge ((hc' n i hi).trans
    (Finset.single_le_sum (f:=residual ε (evolve L ε η S n))
      (fun k _ => (res_pos v.eps v.upper _ k).le) hi))).elim

#print axioms pure_persistent
#print axioms pure_finite

end MAIS.CoinLine.Mixed.Geometry
