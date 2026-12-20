module

public import OneStep
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Finite telescoping version of the recruited-unit argument.
For a row with initially positive readout, compare increments directly to the
increment in its probe gate. No bound on the initial parameters is assumed. -/
noncomputable section
namespace MAIS.CoinLine
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {j : Fin m}

def Traj (L : ℕ) (η : ℝ) (T : ℕ → Net m) : Prop :=
  ∀ n, T (n+1) = step L η (T n)

theorem Traj.tail (hT : Traj L η T) (k : ℕ) :
    Traj L η (fun n => T (k+n)) := fun n => hT (k+n)

theorem Traj.a_mono (hT : Traj L η T) (hη : 0 ≤ η) (j : Fin m) :
    Monotone (fun n => (T n j).1) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hT n]
  exact readout_le _ hη _ _

theorem Traj.term_mono (hT : Traj L η T) (hη : 0 ≤ η) (j : Fin m) {x : Point}
    (hx : ∀ i : Fin L, 1 ≤ ip (train i) x) :
    Monotone (fun n => term (T n) j x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hT n]
  exact term_le hη _ _ hx

theorem Traj.probe_mono (hT : Traj L η T) (hη : 0 ≤ η) :
    Monotone (fun n => f (T n) (probe L)) := by
  intro n k h
  exact Finset.sum_le_sum fun j _ => hT.term_mono hη j ip_probe h

theorem Traj.row_probe_bound (hT : Traj L η T) (hη : 0 ≤ η)
    {M : ℝ} (hf : ∀ n, f (T n) (probe L) ≤ M) (j : Fin m) :
    ∃ B : ℝ, ∀ n, term (T n) j (probe L) ≤ B := by
  refine ⟨M - f (T 0) (probe L) + term (T 0) j (probe L), fun n => ?_⟩
  have hs := Finset.single_le_sum
    (f := fun r => term (T n) r (probe L) - term (T 0) r (probe L))
    (fun r _ => sub_nonneg.mpr (hT.term_mono hη r ip_probe (Nat.zero_le n)))
    (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib] at hs
  unfold f at hf ⊢
  linarith only [hs, hf n]

theorem Traj.probe_gate_bound (hT : Traj L η T) (hη : 0 ≤ η)
    {M : ℝ} (hf : ∀ n, f (T n) (probe L) ≤ M) (ha : 0 < (T 0 j).1) :
    ∃ P : ℝ, ∀ n, gate (T n j).2 (probe L) ≤ P := by
  obtain ⟨B, hB⟩ := hT.row_probe_bound hη hf j
  refine ⟨B / (T 0 j).1, fun n => (le_div_iff₀ ha).mpr ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) ha.le).trans
    ((mul_le_mul_of_nonneg_right (hT.a_mono hη j (Nat.zero_le n)) (le_max_right _ _)).trans
      (hB n))

def cap (L : ℕ) : ℝ := 1 + 2 * (L : ℝ) ^ 2

theorem cap_nonneg (L : ℕ) : 0 ≤ cap L := by unfold cap; positivity

theorem train_cap (k i : Fin L) : ip (train k) (train i) ≤ cap L * ip (train k) (probe L) := by
  refine le_trans ?_ (le_mul_of_one_le_right (cap_nonneg L) (ip_probe k))
  have hu : (k.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast k.isLt.le
  have hv : (i.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast i.isLt.le
  simp only [ip, train, cap]
  nlinarith only [mul_le_mul hu hv (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem Traj.train_budget (hT : Traj L η T) (hη : 0 ≤ η) (ha : 0 < (T 0 j).1)
    (i : Fin L) (n : ℕ) :
    z (T n j).2 i ≤ z (T 0 j).2 i +
      cap L * (gate (T n j).2 (probe L) - gate (T 0 j).2 (probe L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : 0 ≤ (T n j).1 := ha.le.trans (hT.a_mono hη j (Nat.zero_le n))
    have hs : (∑ k ∈ mask L (T n j).2, beta (T n) k * ip (train k) (train i)) ≤
        cap L * ∑ k ∈ mask L (T n j).2, beta (T n) k * ip (train k) (probe L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_left_comm (cap L)]
      exact mul_le_mul_of_nonneg_left (train_cap k i) (beta_pos _ _).le
    have hd := mul_le_mul_of_nonneg_left hs (mul_nonneg hη ha')
    unfold z at ih ⊢
    rw [hT n, gate_eq, gate_eq]
    linarith only [ih, hd]

theorem Traj.train_bound (hT : Traj L η T) (hη : 0 ≤ η) (ha : 0 < (T 0 j).1)
    {P : ℝ} (hP : ∀ n, gate (T n j).2 (probe L) ≤ P) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (n : ℕ) (i : Fin L), z (T n j).2 i ≤ Z := by
  let Z₀ := ∑ i : Fin L, |z (T 0 j).2 i|
  refine ⟨max (Z₀ + cap L * (P - gate (T 0 j).2 (probe L))) 0, le_max_right _ _,
    fun n i => ?_⟩
  have hb : z (T 0 j).2 i ≤ Z₀ := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k : Fin L => |z (T 0 j).2 k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ i))
  exact (hT.train_budget hη ha i n).trans
    ((add_le_add hb (mul_le_mul_of_nonneg_left (sub_le_sub (hP n) le_rfl) 
      (cap_nonneg L))).trans (le_max_left _ _))

theorem Traj.readout_budget (hT : Traj L η T) (hη : 0 ≤ η) (ha : 0 < (T 0 j).1)
    {Z : ℝ} (hZ : 0 ≤ Z) (hz : ∀ (n : ℕ) (i : Fin L), z (T n j).2 i ≤ Z) (n : ℕ) :
    (T 0 j).1 * ((T n j).1 - (T 0 j).1) ≤
      Z * (gate (T n j).2 (probe L) - gate (T 0 j).2 (probe L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha' : (T 0 j).1 ≤ (T n j).1 := hT.a_mono hη j (Nat.zero_le n)
    have hs : (T 0 j).1 * (∑ k ∈ mask L (T n j).2, beta (T n) k * z (T n j).2 k) ≤
        Z * (T n j).1 * ∑ k ∈ mask L (T n j).2, beta (T n) k * ip (train k) (probe L) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_left_comm (T 0 j).1, mul_left_comm (Z * (T n j).1)]
      apply mul_le_mul_of_nonneg_left _ (beta_pos _ _).le
      refine (mul_le_mul_of_nonneg_left (hz n k) ha.le).trans ?_
      rw [mul_comm _ Z]
      exact (mul_le_mul_of_nonneg_left ha' hZ).trans
        (le_mul_of_one_le_right (mul_nonneg hZ (ha.le.trans ha')) (ip_probe k))
    rw [hT n, readout_eq, gate_eq]
    linarith only [ih, mul_le_mul_of_nonneg_left hs hη]

theorem Traj.positive_bounds (hT : Traj L η T) (hη : 0 ≤ η)
    {M : ℝ} (hf : ∀ n, f (T n) (probe L) ≤ M) (ha : 0 < (T 0 j).1) :
    ∃ A Z : ℝ, (∀ n, (T n j).1 ≤ A) ∧ ∀ (n : ℕ) (i : Fin L), term (T n) j (train i) ≤ Z := by
  obtain ⟨P, hP⟩ := hT.probe_gate_bound hη hf ha
  obtain ⟨Z, hZ, hz⟩ := hT.train_bound hη ha hP
  let A := Z * (P - gate (T 0 j).2 (probe L)) / (T 0 j).1 + (T 0 j).1
  have hb (n : ℕ) : (T n j).1 ≤ A := by
    apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact (hT.readout_budget hη ha hZ hz n).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (hP n) le_rfl) hZ)
  refine ⟨A, A * Z, hb, fun n i => ?_⟩
  exact mul_le_mul (hb n) (max_le (hz n i) hZ) (le_max_right _ _) (ha.le.trans (hb 0))

theorem Traj.all_train_bound (hT : Traj L η T) (hη : 0 ≤ η)
    {M : ℝ} (hf : ∀ n, f (T n) (probe L) ≤ M) (i : Fin L) :
    ∃ B : ℝ, ∀ n, f (T n) (train i) ≤ B := by
  have row (j : Fin m) : ∃ b : ℝ, ∀ n, term (T n) j (train i) ≤ b := by
    by_cases ha : ∃ k, 0 < (T k j).1
    · obtain ⟨k, hk⟩ := ha
      obtain ⟨_, b, _, hb⟩ := (hT.tail k).positive_bounds (j := j) hη (fun n => hf (k+n)) hk
      refine ⟨b, fun n => ?_⟩
      exact (hT.term_mono hη j (fun r => ip_train r i) (Nat.le_add_left n k)).trans (hb n i)
    · exact ⟨0, fun n => mul_nonpos_of_nonpos_of_nonneg
        (not_lt.mp fun h => ha ⟨n,h⟩) (le_max_right _ _)⟩
  choose b hb using row
  exact ⟨∑ j, b j, fun n => Finset.sum_le_sum fun j _ => hb j n⟩

end MAIS.CoinLine
