module
public import ShiftLock
@[expose] public section

/-! Pointwise estimates on a sign-stable tail. The same dichotomy applies
to any mask schedule, without requiring any summability assumption. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {R : ℕ → Row} {M : ℕ → ℝ}

structure Stays (L : ℕ) (η s : ℝ) (R : ℕ → Row) (M : ℕ → ℝ) : Prop where
  sign : s^2 = 1
  pos : ∀ n, 0 < A s (R n)
  step : ∀ n, Motion L η s (M n) (R n) (R (n+1))

def shift (s : ℝ) (q : Row) := N q + A s q - T s q

namespace Stays

theorem mono (h : Stays L η s R M) (v : Valid L ε η) :
    Monotone (fun n => T s (R n)) :=
  monotone_nat_of_le_succ (fun n => (h.step n).incr v (h.pos n))

theorem distance (h : Stays L η s R M) (_v : Valid L ε η) {n k : ℕ} (hn : n ≤ k) :
    norm₂ ((R k).2 - (R n).2) ≤ B L * (T s (R k) - T s (R n)) ∧
    |(R k).2.1-(R n).2.1| ≤ T s (R k)-T s (R n) := by
  induction k, hn using Nat.le_induction with
  | base => simp [norm₂]
  | succ k _ ih =>
    constructor
    · have hg := ntriangle ((R (k+1)).2 - (R k).2) ((R k).2 - (R n).2)
      rw [sub_add_sub_cancel] at hg
      linarith only [hg,ih.1,(h.step k).hidden,
        mul_le_mul_of_nonneg_left (h.step k).lo (bpos L).le]
    · have hh := abs_add_le ((R (k+1)).2.1-(R k).2.1) ((R k).2.1-(R n).2.1)
      rw [sub_add_sub_cancel] at hh
      linarith only [ih.2,(h.step k).bias,hh]

theorem lower (h : Stays L η s R M) (n : ℕ) :
    -(A s (R 0))^2 ≤ imbalance (R n) := by
  induction n with
  | zero =>
    rw [A_sq h.sign,imbalance]
    linarith only [sq_nonneg (norm₂ (R 0).2)]
  | succ n ih => exact (le_min ih (neg_nonpos.mpr (sq_nonneg _))).trans (h.step n).loss

theorem span (h : Stays L η s R M) (v : Valid L ε η) (n : ℕ) :
    N (R n) ≤ N (R 0) + B L * (T s (R n) - T s (R 0)) ∧
    A s (R n) ≤ N (R n) + A s (R 0) := by
  constructor
  · have hn := ntriangle ((R n).2-(R 0).2) (R 0).2
    rw [sub_add_cancel] at hn
    unfold N
    linarith only [hn,(h.distance v (Nat.zero_le n)).1]
  · apply le_of_sq_le_sq _ (add_nonneg (show 0 ≤ N (R n) from n2 _) (h.pos 0).le)
    have he : imbalance (R n) = N (R n)^2 - A s (R n)^2 := by rw [A_sq h.sign];rfl
    linarith only [he,h.lower n,mul_nonneg (show 0 ≤ N (R n) from n2 _) (h.pos 0).le]

theorem cap (h : Stays L η s R M) (v : Regime L ε η) (n : ℕ) :
    A s (R n) ≤ B L * (T s (R n) + shift s (R 0)) := by
  have h1 := (h.span v.toValid n)
  have hb : 0 ≤ B L - 1 := by linarith only [b_min v]
  unfold shift
  linarith only [h1.1,h1.2,mul_nonneg hb (add_nonneg (show 0 ≤ N (R 0) from n2 _) (h.pos 0).le)]

theorem upper (h : Stays L η s R M) (v : Regime L ε η) (n : ℕ) :
    imbalance (R n) ≤ N (R 0)^2 + (T s (R n) + shift s (R 0))^2 / 1024 := by
  induction n with
  | zero =>
    unfold imbalance N
    linarith only [sq_nonneg ((R 0).1),sq_nonneg (T s (R 0)+shift s (R 0))]
  | succ n ih =>
    have hb := bpos L
    have hη := v.pos
    have hΔ := (h.step n).incr v.toValid (h.pos n)
    have hp : 0 ≤ T s (R n) + shift s (R 0) :=
      nonneg_of_mul_nonneg_right ((h.pos _).le.trans (h.cap v n)) hb
    have h1 : η * B L ^ 2 * A s (R n) ≤ (T s (R n) + shift s (R 0)) / 512 := by
      linarith only [mul_le_mul_of_nonneg_left (h.cap v n)
        (show 0 ≤ η*(B L)^2 by positivity),mul_le_mul_of_nonneg_right v.cube hp]
    linarith only [ih,(h.step n).gain,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hΔ),
      sq_nonneg (T s (R (n+1))-T s (R n))]

end Stays

def escapes (s : ℝ) (R : ℕ → Row) := Tendsto (fun n => T s (R n)) atTop atTop

structure Hot (L : ℕ) (s : ℝ) (q : Row) : Prop where
  sign : s^2 = 1
  pos : 0 < T s q
  read : 0 < A s q
  cap : A s q ≤ 2*B L*T s q
  base : T s q ≤ 2*A s q
  thin : N q ≤ 2*A s q
  bias : |q.2.1| ≤ (1+1/(16*B L))*T s q

theorem hot (h : Stays L η s R M) (v : Regime L ε η) (up : escapes s R) :
    ∀ᶠ n in atTop, Hot L s (R n) := by
  have hb := bpos L
  filter_upwards [up.eventually (eventually_gt_atTop 0),
    up.eventually (eventually_ge_atTop (shift s (R 0))),
    up.eventually (eventually_ge_atTop (8*N (R 0))),
    up.eventually (eventually_ge_atTop (16*B L*(|(R 0).2.1|-T s (R 0))))] with n hp h1 h2 h3
  have ha := h.pos n
  have hx := h.cap v n
  have ht : T s (R n)^2 ≤ 2*N (R n)^2 := tilt_sq h.sign _
  have hq : 0 ≤ T s (R n)+shift s (R 0) := nonneg_of_mul_nonneg_right (ha.le.trans hx) hb
  have hi : N (R n)^2 - A s (R n)^2 ≤ (T s (R n))^2/32 := by
    have hi : imbalance (R n) = N (R n)^2 - A s (R n)^2 := by rw [A_sq h.sign];rfl
    have h0 : 0 ≤ N (R 0) := n2 _
    have h4 := pow_le_pow_left₀ hq (show T s (R n) + shift s (R 0) ≤ 2*T s (R n) by linarith) 2
    linarith only [h.upper v n, hi,h4,pow_le_pow_left₀ (by positivity) h2 2,sq_nonneg (T s (R n))]
  refine ⟨h.sign,hp,ha,?_,?_,?_,?_⟩
  · linarith only [hx,mul_le_mul_of_nonneg_left h1 hb.le]
  · nlinarith only [ha,hi,ht]
  · nlinarith only [ha,hi,ht]
  · have ht := abs_add_le ((R n).2.1 - (R 0).2.1) (R 0).2.1
    rw [sub_add_cancel] at ht
    have h4 : |(R 0).2.1|-T s (R 0) ≤ 1/(16*B L)*T s (R n) := by
      rw [one_div,inv_mul_eq_div]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h3])
    linarith only [ht,h4,(h.distance v.toValid (Nat.zero_le n)).2]

#print axioms hot

end MAIS.CoinLine.Mixed.Geometry
