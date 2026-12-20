module
public import TiltComparison
@[expose] public section

/-! Eventual deep penetration of every sign-stable escaping negative
unit. No assumption on any of the other units is used. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {R : ℕ → Row} {M : ℕ → ℝ}

variable {D : ℕ → Net m} {mass : ℝ}
def w (L : ℕ) (q : Row) := gate q.2 (probe L)
def rows (D : ℕ → Net m) (j : Fin m) (n : ℕ) := D n j
def masses (L : ℕ) (ε : ℝ) (D : ℕ → Net m) (j : Fin m) (n : ℕ) := ctrl L ε (D n) j
def Runs (L : ℕ) (ε η : ℝ) (D : ℕ → Net m) := ∀ n, D (n+1) = update L ε η (D n)

theorem probe_size (v : Regime L ε η) : norm₂ (point (probe L)) ≤ B L := by
  have hh := height_range v
  apply le_of_sq_le_sq _ (bpos L).le
  rw [norm2_sq]
  change (1:ℝ)^2 + height L ^ 2 + 0^2 ≤ _
  unfold B
  have hw : 0 ≤ height L := by linarith
  nlinarith only [hw,hh.2.1]

theorem gate_bound {x : Point} (hb : norm₂ (point x) ≤ B L) (u : Hidden) :
    |gate u x| ≤ B L * norm₂ u := by
  rw [show gate u x = dot u (point x) by simp [gate,dot,point],mul_comm (B L)]
  exact (dot_le _ _).trans (mul_le_mul_of_nonneg_left hb (n2 u))

theorem Hot.slow (h : Hot L s q) (v : Regime L ε η)
    (ma : Motion L η s mass q r) :
    |w L r - w L q| ≤ T s q / 256 ∧ T s r-T s q ≤ T s q / 256 := by
  have hp := v.pos
  have hb := bpos L
  have ha := h.read
  have hc : η * B L ^ 2 * A s q * mass ≤ T s q / 256 := by
    linarith only [mul_le_of_le_one_right (show 0 ≤ η * B L ^ 2 * A s q by positivity) ma.le,
      mul_le_mul_of_nonneg_left h.cap (show 0 ≤ η * B L ^ 2 by positivity),
      mul_le_mul_of_nonneg_right v.cube h.pos.le]
  constructor
  · rw [show w L r - w L q = gate (r.2-q.2) (probe L) by
      simp only [w,gate,Prod.fst_sub,Prod.snd_sub];ring]
    exact (gate_bound (probe_size v) _).trans (by
      linarith only [hc,mul_le_mul_of_nonneg_left ma.hidden hb.le])
  · have hL : (L:ℝ) ≤ B L ^ 2 := by unfold B;nlinarith [Nat.cast_nonneg (α:=ℝ) L]
    have hm := ma.nn
    linarith only [ma.hi,hc,mul_le_mul_of_nonneg_left hL
      (show 0 ≤ η * A s q * mass by positivity)]

theorem coeff_pos (v : Regime L ε η) (i : Datum L) : 0 < coeff i :=
  (show 0 < 1 / B L from one_div_pos.mpr (bpos L)).trans_le (coeff_bounds v i).1

theorem dich (i : Datum L) : label i = 1 ∨ label i = -1 := by
  unfold label
  split <;> simp

theorem Hot.negative (h : Hot L (-1) q) (v : Regime L ε η)
    (hw : w L q ≤ T (-1) q / 4) :
    ∀ i ∈ live L q.2, label i = -1 := by
  intro i hi
  refine (dich i).resolve_left ?_
  intro hs
  have hh := h.compare v (.inl hs)
  have hc : 0 < -1*gate q.2 (probe L) + 5/16*T (-1) q := by
    unfold w at hw
    linarith only [hw,h.pos]
  have hr : 0 < gate q.2 (x i) := mem_live.mp hi
  linarith only [hh,hr,mul_pos (coeff_pos v i) hc]

theorem probe_ge (v : Regime L ε η) (i : Datum L) :
    (x i).1 - (x i).2 ≤ ip (x i) (probe L) := by
  change (p i:ℝ) - c i ≤ 1 + p i * height L + (c i:ℝ)*0
  linarith only [mul_le_mul_of_nonneg_left (height_range v).1 (Nat.cast_nonneg (p i)),
    Nat.cast_nonneg (α:=ℝ) (p i),Nat.cast_nonneg (α:=ℝ) (c i)]

theorem low_step (v : Regime L ε η) (h : Hot L (-1) (S j))
    (hw : w L (S j) ≤ T (-1) (S j) / 4) :
    T (-1) (update L ε η S j) - T (-1) (S j) ≤ w L (update L ε η S j) - w L (S j) := by
  unfold T w
  rw [tilt_step,full_gate,add_sub_cancel_left]
  have hl := h.negative v hw
  have hc : delta (force L ε S j) ≤
      -(∑ i ∈ live L (S j).2, residual ε S i * label i * ip (x i) (probe L)) := by
    simp only [delta,force,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,
      Prod.smul_fst,smul_eq_mul,point,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [hl i hi]
    linarith only [mul_le_mul_of_nonneg_left (probe_ge v i) (res_pos v.eps v.upper S i).le]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg v.pos.le
    (show 0 ≤ -1*(S j).1 from h.read.le))]

theorem deep_probe (v : Regime L ε η) (d : Runs L ε η D)
    (h : Stays L η (-1) (rows D j) (masses L ε D j)) (up : escapes (-1) (rows D j)) :
    ∀ᶠ n in atTop, T (-1) (D n j) / 8 ≤ w L (D n j) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hot h v up)
  have hbound (n : ℕ) (hn : k ≤ n) :
      T (-1) (D n j)/8 ≤ w L (D n j) ∨
      w L (D k j) + T (-1) (D n j) - T (-1) (D k j) ≤ w L (D n j) := by
    induction n, hn using Nat.le_induction with
    | base => exact .inr (by linarith)
    | succ n hn ih =>
      have hs : Hot L (-1) (D n j) := hk n hn
      rcases le_total (w L (D n j)) (T (-1) (D n j)/4) with hw|hw
      · have hu := low_step v hs hw
        rw [←d n] at hu
        have mh : T (-1) (D n j) ≤ T (-1) (D (n+1) j) :=
          (h.step n).incr v.toValid (h.pos n)
        rcases ih with hg|hg
        · left; linarith
        · right; linarith
      · left
        have hh := hs.slow v (h.step n)
        simp only [rows] at hh
        linarith only [hw,hs.pos,(abs_le.mp hh.1).1,hh.2]
  filter_upwards [eventually_ge_atTop k, up.eventually
    (eventually_ge_atTop (2*(T (-1) (D k j) - w L (D k j))))] with n hn hx
  simp only [rows] at hx
  have hp : 0 < T (-1) (D n j) := (hk n hn).pos
  exact (hbound n hn).elim id (fun hz => by linarith)

#print axioms deep_probe

end MAIS.CoinLine.Mixed.Geometry
