module
public import MixTerminal
@[expose] public section

/-! A bounded surviving row need not have a limiting readout separated
from zero. In fact its readout goes to zero when all other rows are dead. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {D : ℕ → Net m} {R : ℕ → Row} {M : ℕ → ℝ} {u : Hidden}

theorem Stays.component (h : Stays L η s R M) (v : Valid L ε η) (hd : ¬ escapes s R)
    (b : Hidden → ℝ) (hh : ∀ u w, |b u-b w| ≤ norm₂ (u-w)) :
    ∃ x, Tendsto (fun n => b (R n).2) atTop (𝓝 x) := by
  obtain ⟨t,ht⟩ := h.integrates v hd
  obtain ⟨c,hc⟩ := h.bounded v hd
  let X n := b (R n).2 - B L*T s (R n)
  have ha : Antitone X := by
    intro n k hn
    have he := (le_abs_self _).trans ((hh _ _).trans (h.distance v hn).1)
    unfold X
    linarith only [he]
  have hb : BddBelow (Set.range X) := by
    refine ⟨b 0 - c - B L*t,?_⟩
    rintro _ ⟨n,rfl⟩
    have h1 := hh (R n).2 0
    rw [sub_zero] at h1
    have h2 : T s (R n) ≤ t :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht
        (by filter_upwards [eventually_ge_atTop n] with k hk;exact h.mono v hk)
    have h3 : norm₂ (R n).2 ≤ c := (hc n).1
    unfold X
    linarith only [(abs_le.mp h1).1,h3,mul_le_mul_of_nonneg_left h2 (bpos L).le]
  have hx := (tendsto_atTop_ciInf ha hb).add (ht.const_mul (B L))
  refine ⟨_,hx.congr' (.of_forall fun n => ?_)⟩
  exact sub_add_cancel _ _

theorem Stays.hidden_limit (h : Stays L η s R M) (v : Valid L ε η) (hd : ¬ escapes s R) :
    ∃ u, Tendsto (fun n => (R n).2) atTop (𝓝 u) := by
  have hc (u w : Hidden) :
      |u.1 - w.1| ≤ norm₂ (u-w) ∧ |u.2.1 - w.2.1| ≤ norm₂ (u-w) ∧
      |u.2.2 - w.2.2| ≤ norm₂ (u-w) := by
    have ht := n2 (u-w)
    refine ⟨le_of_sq_le_sq ?_ ht,le_of_sq_le_sq ?_ ht,le_of_sq_le_sq ?_ ht⟩ <;>
      simp only [norm2_sq,sq_abs,Prod.fst_sub,Prod.snd_sub] <;>
      linarith only [sq_nonneg (u.1-w.1),sq_nonneg (u.2.1-w.2.1),sq_nonneg (u.2.2-w.2.2)]
  obtain ⟨a,ha⟩ := h.component v hd (fun u => u.1) fun x y => (hc x y).1
  obtain ⟨b,hb⟩ := h.component v hd (fun u => u.2.1) fun x y => (hc x y).2.1
  obtain ⟨c,hc⟩ := h.component v hd (fun u => u.2.2) fun x y => (hc x y).2.2
  exact ⟨(a,b,c),ha.prodMk_nhds (hb.prodMk_nhds hc)⟩

theorem Runs.fixed (d : Runs L ε η D) (h : off L (D 0 j).2) (n : ℕ) : D n j = D 0 j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [d n,off_fixed (show off L (D n j).2 by rw [ih];exact h),ih]

structure Sole (L : ℕ) (ε η s : ℝ) (D : ℕ → Net m) (j : Fin m) : Prop where
  runs : Runs L ε η D
  rest : ∀ i, i ≠ j → off L (D 0 i).2
  awake : ∀ n, ¬ off L (D n j).2
  sign : s^2 = 1
  pos : ∀ n, 0 < A s (D n j)
  bounded : ¬ escapes s (rows D j)

namespace Sole
variable (h : Sole L ε η s D j)
include h

theorem stays (v : Valid L ε η) : Stays L η s (rows D j) (masses L ε D j) :=
  h.runs.stays v h.sign h.pos

theorem train_eq (n : ℕ) (i : Datum L) : f (D n) (x i) = P (D n j) (x i) := by
  unfold f
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_
  intro k _ hk
  have hh := h.rest k hk
  have hi : gate (D 0 k).2 (x i) ≤ 0 := hh i
  rw [term,h.runs.fixed hh,max_eq_right hi,mul_zero]

theorem remainder (n : ℕ) (x : Point) :
    f (D n) x = P (D n j) x + part ({j}ᶜ) (D 0) x := by
  rw [split_f (D n) {j}]
  unfold part
  rw [Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h.runs.fixed (h.rest k (by simpa using hk))]

theorem active_floor (v : Regime L ε η) :
    ∃ c, 0 < c ∧ ∀ n, c ≤ ctrl L ε (D n) j := by
  obtain ⟨C,hc⟩ := (h.stays v.toValid).bounded v.toValid h.bounded
  have hL : (0:ℝ) < L := by exact_mod_cast v.length
  have hp := v.eps
  have hb := bpos L
  refine ⟨minWeight L ε / (1 + Real.exp (C*(B L*C))),by unfold minWeight;positivity,?_⟩
  intro n
  have hx := h.awake n
  unfold off at hx
  push_neg at hx
  obtain ⟨i,hi⟩ := hx
  have hr : N (D n j) ≤ C ∧ A s (D n j) ≤ C := hc n
  have ht : 0 ≤ C := (h.pos n).le.trans hr.2
  have hi' : label i * f (D n) (x i) ≤ C*(B L*C) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,label_abs,one_mul,h.train_eq,P,abs_mul,read_abs h.sign (h.pos n),
      abs_of_nonneg (le_max_right (gate (D n j).2 (x i)) 0)]
    exact mul_le_mul hr.2
      (max_le (((le_abs_self _).trans (gate_bound (point_length i) _)).trans
        (mul_le_mul_of_nonneg_left hr.1 hb.le)) (mul_nonneg hb.le ht)) (le_max_right _ _) ht
  apply le_trans _ (Finset.single_le_sum (f:=residual ε (D n))
    (fun i _ => (res_pos v.eps v.upper _ i).le) (mem_live.mpr hi))
  exact div_le_div₀ (weight_pos v.eps v.upper i).le (weight_lb v.upper i)
    (show 0 < 1+Real.exp (label i * f (D n) (x i)) by positivity)
    (add_le_add_right (Real.exp_le_exp.mpr hi') _)

theorem extinction (v : Regime L ε η) :
    Tendsto (fun n => (D n j).1) atTop (𝓝 0) := by
  obtain ⟨c,hc,hl⟩ := h.active_floor v
  have hv := h.stays v.toValid
  have hη := mul_pos v.pos hc
  have ht : Tendsto (fun n => (T s (D (n+1) j)-T s (D n j))/(η*c)) atTop (𝓝 0) := by
    simpa [rows] using (hv.shifts v.toValid h.bounded).div_const (η*c)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => abs_nonneg _) (fun n => (le_div_iff₀ hη).mpr ?_)
  rw [read_abs h.sign (h.pos n)]
  have lo : η * A s (D n j) * ctrl L ε (D n) j ≤ T s (D (n+1) j)-T s (D n j) :=
    (hv.step n).lo
  linarith only [lo,mul_le_mul_of_nonneg_left (hl n) (mul_nonneg v.pos.le (h.pos n).le)]

#print axioms extinction
#print axioms Stays.hidden_limit
end Sole

end MAIS.CoinLine.Mixed.Geometry
