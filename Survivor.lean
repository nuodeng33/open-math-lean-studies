module

public import GateBounds
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-! Deterministic convergence without excluding any finite-time ties. On a
persistent row the decrease of one positive training gate bounds the decreases
of the three test gates at (0,0), (1,0), (0,1). These three span the hidden
coordinates. This avoids separate series and summability arguments. -/
noncomputable section
open Filter Set
open scoped Topology
namespace MAIS.CoinLine
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {j : Fin m}

def persistent (L : ℕ) (T : ℕ → Net m) (j : Fin m) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun i => ∀ n, 0 < z (T n j).2 i

theorem mem_persistent {i : Fin L} :
    i ∈ persistent L T j ↔ ∀ n, 0 < z (T n j).2 i := by
  classical
  simp [persistent]

theorem Traj.gate_anti (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) (j : Fin m) {x : Point}
    (hx : ∀ i : Fin L, 1 ≤ ip (train i) x) :
    Antitone (fun n => gate (T n j).2 x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [hT n]
  rcases le_or_gt (T n j).1 0 with h|h
  · exact gate_ge hη h hx
  · rw [row_fixed (S := T n) (j := j) (L := L) (fun i => not_lt.mp fun hi => hn n ⟨j,i,h,hi⟩)]

theorem Traj.masks_stabilize (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) :
    ∀ᶠ n in atTop, ∀ j, mask L (T n j).2 = persistent L T j := by
  apply eventually_all.mpr
  intro j
  have he : ∀ᶠ n in atTop, ∀ i : Fin L,
      0 < z (T n j).2 i ↔ ∀ k, 0 < z (T k j).2 i := by
    apply eventually_all.mpr
    intro i
    by_cases h : ∀ k, 0 < z (T k j).2 i
    · exact Eventually.of_forall fun n => ⟨fun _ => h, fun _ => h n⟩
    · push Not at h
      obtain ⟨k,hk⟩ := h
      filter_upwards [eventually_ge_atTop k] with n hkn
      have hle : z (T n j).2 i ≤ 0 :=
        (hT.gate_anti hη hn j (fun s => ip_train s i) hkn).trans hk
      exact ⟨fun hp => (hle.not_gt hp).elim,fun h' => h' n⟩
  filter_upwards [he] with n hh
  exact Finset.ext fun i => mem_mask.trans ((hh i).trans mem_persistent.symm)

theorem test_gate_cap {x : Point} (hx : x.1 ≤ 1) (hy : x.2 ≤ 1) (k i : Fin L) :
    ip (train i) x ≤ (1 + 2 * (L : ℝ)) * ip (train i) (train k) := by
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (ip_train i k))
  have hi : (i.val : ℝ) ≤ L := by exact_mod_cast i.isLt.le
  simp only [ip,train]
  linarith only [hi,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg i.val),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg L)]

theorem Traj.test_gate_limit (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) {k : Fin L} (hk : k ∈ persistent L T j)
    (x : Point) (hx : 0 ≤ x.1) (hy : 0 ≤ x.2) (hx' : x.1 ≤ 1) (hy' : x.2 ≤ 1) :
    ∃ p : ℝ, Tendsto (fun n => gate (T n j).2 x) atTop (𝓝 p) := by
  let C := 1 + 2 * (L : ℝ)
  let u := fun n => gate (T n j).2 x
  let v := fun n => z (T n j).2 k
  have hv (n) : 0 < v n := mem_persistent.mp hk n
  have hmono : Monotone (fun n => u n - C * v n) := by
    apply monotone_nat_of_le_succ
    intro n
    have ha : (T n j).1 ≤ 0 := not_lt.mp fun h => hn n ⟨j,k,h,hv n⟩
    have hsum :
        ∑ i ∈ mask L (T n j).2, beta (T n) i * ip (train i) x ≤
        C * ∑ i ∈ mask L (T n j).2, beta (T n) i * ip (train i) (train k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (test_gate_cap hx' hy' k i) (beta_pos _ _).le
    have hmul := mul_le_mul_of_nonpos_left hsum (mul_nonpos_of_nonneg_of_nonpos hη ha)
    simp only [u,v,z,hT n,gate_eq]
    linarith only [hmul]
  refine ⟨_, tendsto_atTop_ciInf (hT.gate_anti hη hn j (ip_ge_one hx hy)) ?_⟩
  refine ⟨u 0 - C * v 0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (hmono (Nat.zero_le n)).trans (sub_le_self _ (mul_nonneg
    (show 0 ≤ C by unfold C; positivity) (hv n).le))

theorem Traj.row_limit (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) (j : Fin m) :
    ∃ b, Tendsto (fun n => T n j) atTop (𝓝 b) := by
  rcases (persistent L T j).eq_empty_or_nonempty with h|⟨k,hk⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hT.masks_stabilize hη hn)
    refine ⟨T N j,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn'
    induction n,hn' using Nat.le_induction with
    | base => rfl
    | succ n hn' ih =>
      rw [hT n, row_fixed (j := j) (fun i => not_lt.mp (fun hi => by
        have hmem := mem_mask.mpr hi
        rw [hN n hn' j,h] at hmem
        exact Finset.notMem_empty _ hmem))]
      exact ih
  · have hb : BddAbove (range fun n => (T n j).1) := by
      refine ⟨0,?_⟩
      rintro _ ⟨n,rfl⟩
      exact not_lt.mp fun ha => hn n ⟨j,k,ha,mem_persistent.mp hk n⟩
    have ha := tendsto_atTop_ciSup (hT.a_mono hη j) hb
    obtain ⟨a,h0⟩ := hT.test_gate_limit hη hn hk (0,0) le_rfl le_rfl zero_le_one zero_le_one
    obtain ⟨b,h1⟩ := hT.test_gate_limit hη hn hk (1,0) zero_le_one le_rfl le_rfl zero_le_one
    obtain ⟨c,h2⟩ := hT.test_gate_limit hη hn hk (0,1) le_rfl zero_le_one zero_le_one le_rfl
    have hb' := h1.sub h0
    have hc' := h2.sub h0
    simp [gate] at h0 hb' hc'
    exact ⟨_,ha.prodMk_nhds (h0.prodMk_nhds (hb'.prodMk_nhds hc'))⟩

theorem Traj.limit_of_no_recruitment (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) :
    ∃ S, Tendsto T atTop (𝓝 S) := by
  choose b hb using hT.row_limit hη hn
  exact ⟨b,tendsto_pi_nhds.mpr hb⟩

#print axioms Traj.limit_of_no_recruitment
end MAIS.CoinLine
