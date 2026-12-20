module
public import RowMotion
@[expose] public section

/-! A single shifted quadratic invariant handles both readout dominance
and the two signed tilt cones.  Only the classified L=4 union requires
the unshifted entrance test. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}

variable {b γ mass : ℝ}

structure Fence (L : ℕ) (s b γ : ℝ) (q : Row) : Prop where
  sign : s^2 = 1
  shift : 0 ≤ b
  low : 1/512 ≤ γ
  high : γ ≤ 1/8
  cross : γ * b^2 ≤ b^2/512
  pos : 0 < A s q
  tilt : 0 < T s q + b
  cap : A s q ≤ 2 * B L * (T s q + b)
  energy : imbalance q ≤ γ * (T s q + b)^2 - b^2/128

theorem Fence.strong (h : Fence L s b γ q) :
    N q ^ 2 / 2 + b^2/256 ≤ A s q ^ 2 := by
  have hh : 0 ≤ γ := by linarith only [h.low]
  have ht : T s q ^2 ≤ 2*N q ^2 := tilt_sq h.sign _
  have hI : imbalance q = N q ^ 2 - A s q ^ 2 := by rw [A_sq h.sign];rfl
  have hp := mul_le_mul_of_nonneg_left
    (show (T s q+b)^2 ≤ 2*(T s q)^2 + 2*b^2 by linarith only [sq_nonneg (T s q-b)]) hh
  linarith only [h.energy,hI,hp,mul_le_mul_of_nonneg_right h.high (sq_nonneg (T s q)),h.cross,ht]

theorem Fence.width (h : Fence L s b γ q) : N q ≤ 2*A s q := by
  nlinarith only [h.strong,h.pos,sq_nonneg b]

theorem Fence.floor (h : Fence L s b γ q) : T s q + b ≤ 18*A s q := by
  have ht : T s q ^2 ≤ 2*N q ^2 := tilt_sq h.sign _
  have h1 : T s q ≤ 2*A s q := by
    nlinarith only [ht,h.strong,h.pos,sq_nonneg b]
  have h2 : b ≤ 16*A s q := by
    nlinarith only [h.strong,h.pos,sq_nonneg (N q)]
  linarith

theorem Motion.incr (v : Valid L ε η) (ma : Motion L η s mass q r)
    (ha : 0 < A s q) : T s q ≤ T s r :=
  sub_nonneg.mp ((mul_nonneg (mul_nonneg v.pos.le ha.le) ma.nn).trans ma.lo)

theorem advance (v : Regime L ε η) (ma : Motion L η s mass q r)
    (h : Fence L s b γ q) : Fence L s b γ r := by
  have dt := ma.incr v.toValid h.pos
  have hp := h.pos
  have hη := v.pos
  have hB := bpos L
  have hm := ma.nn
  have hr := abs_le.mp ma.read
  have hi := mul_le_mul_of_nonneg_left h.width (show 0 ≤ η*B L by positivity)
  have ha : 0 < A s r := by
    linarith only [hr.1,mul_le_of_le_one_right (show 0 ≤ η * B L * N q from
      mul_nonneg (by positivity) (n2 _)) ma.le,hi,
      mul_le_mul_of_nonneg_right v.tiny hp.le,hp]
  refine ⟨h.sign,h.shift,h.low,h.high,h.cross,ha,by linarith only [h.tilt,dt],?_,?_⟩
  · linarith only [h.cap,hr.2,mul_le_mul_of_nonneg_right hi hm,
      mul_le_mul_of_nonneg_left ma.lo hB.le]
  · have hh : η * B L ^ 2 * A s q ≤ 2*γ*(T s q + b) := by
      have low := v.cube.trans h.low
      linarith only [mul_le_mul_of_nonneg_left h.cap (show 0 ≤ η*(B L)^2 by positivity),
        mul_le_mul_of_nonneg_right low h.tilt.le]
    have hg : 0 ≤ γ := by linarith only [h.low]
    linarith only [ma.gain,h.energy,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr dt),
      mul_nonneg hg (sq_nonneg (T s r-T s q))]

theorem dominant_entrance (hd : q ∈ dominant) :
    ∃ s b γ, Fence 4 s b γ q := by
  obtain ⟨hs,hp⟩ : q.1 ≠ 0 ∧ norm₂ q.2^2 ≤ (31/32:ℝ)*q.1^2 := hd
  obtain ⟨s,hs,ha⟩ : ∃ s, s^2 = (1:ℝ) ∧ 0 < A s q := by
    rcases hs.lt_or_gt with hn|hn
    · exact ⟨-1,by norm_num,by simpa [A] using hn⟩
    · exact ⟨1,by norm_num,by simpa [A] using hn⟩
  have ht : -(3/2)*A s q ≤ T s q := by
    have hh : T s q ^2 ≤ 2*norm₂ q.2 ^2 := tilt_sq hs _
    nlinarith only [hp,hh,A_sq hs q,ha]
  refine ⟨s,2*A s q,1/512,hs,by positivity,le_rfl,by norm_num,by linarith,
    ha,by linarith,?_,?_⟩
  · norm_num [B]
    linarith
  · unfold imbalance
    linarith only [A_sq hs q,hp,sq_nonneg (T s q + 2*A s q)]

theorem cone_entrance (hl : lock q s) : Fence 4 s 0 (1/8) q := by
  obtain ⟨hs,ha,ht,hb,hlo,hhi⟩ := hl
  have he : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  refine ⟨he,le_rfl,by norm_num,le_rfl,by norm_num,ha,by simpa [T],?_,?_⟩
  · rw [add_zero]
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num [B]) ht.le)
    rw [A_sq he]
    norm_num [B,T]
    linarith only [hb,hlo,sq_nonneg (tilt s q.2)]
  · simp only [T,add_zero,imbalance]
    linarith

theorem fence_forever (v : Regime L ε η) (h : Fence L s b γ (S j)) (n : ℕ) :
    Fence L s b γ (evolve L ε η S n j) ∧
    T s (S j)+b ≤ 18*A s (evolve L ε η S n j) := by
  suffices Fence L s b γ (evolve L ε η S n j) ∧ T s (S j) ≤ T s (evolve L ε η S n j)
    from ⟨this.1,(add_le_add_left this.2 b).trans this.1.floor⟩
  induction n with
  | zero => exact ⟨h,le_rfl⟩
  | succ n ih =>
    have ma := motion v.toValid h.sign ih.1.pos
    exact ⟨advance v ma ih.1,ih.2.trans (ma.incr v.toValid ih.1.pos)⟩

#print axioms fence_forever
#print axioms dominant_entrance
#print axioms cone_entrance

end MAIS.CoinLine.Mixed.Geometry
