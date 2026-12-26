module

public import RankCompetition.NR01.TransferScaled
public import RankCompetition.NR01.TransferCapTrace
public import RankCompetition.NR01.TransferWeight

/-! Pointwise boundary estimate. On an active interval the opposite
profile contributes both a quadratic term from the flux and a linear
term from the mixed stress. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology

namespace RankCompetition.NR01.Transfer

lemma tangent_bound {C c y r w : ℝ} (hc : 0 < C) (hs : 18*c^2 ≤ 18*C^2 + 2*C)
    (hw : w ≤ y) (hy : 0 ≤ y) (hr : y ≤ r) :
    (36*C+2)*(w-C) ≤ -18*c^2+18*r^2+2*y := by
  linarith only [hs, sq_nonneg (y-C),pow_le_pow_left₀ hy hr 2,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 36*C+2 by positivity)]

namespace Profile

variable {x A B C : ℝ} {n : ℕ} {a b : Profile n} {i : Fin n}

def merit (a b : Profile n) (C x : ℝ) :=
  ∑ i ∈ a.idx, (Set.Ioo (left (a.center i)) (right (a.center i))).indicator
    (fun _ => a.weightAt b i / 2 - C) x

lemma Quiet.merit (hx : a.Quiet x) (b : Profile n) (C : ℝ) : a.merit b C x = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply Set.indicator_of_notMem
  intro h
  rcases hx j hj with hl | hr
  · exact hl.not_ge h.1.le
  exact hr.not_ge h.2.le

lemma Live.merit (hx : a.Live x i) (b : Profile n) (C : ℝ) :
    a.merit b C x = a.weightAt b i / 2 - C := by
  unfold Profile.merit
  rw [Finset.sum_eq_single_of_mem i hx.1]
  · exact Set.indicator_of_mem hx.2 _
  intro j hj he
  apply Set.indicator_of_notMem
  intro h
  rcases hx.others hj he with hl | hr
  · exact hl.not_ge h.1.le
  exact hr.not_ge h.2.le

lemma cross_trace {k : ℝ} (ha : a.wave.Centered x k A) (hb : b.wave.Centered x 0 B) :
    Trace (fun t => a.wave.cross b.wave (x,t)) (k*B) := by
  have hu := Wave.remove_sq (f := fun t => a.wave.F (x,t)) ha.f
  have hv : Trace (fun t => b.wave.F (x,t)/t^2) B := by simpa using hb.f
  apply (hu.mul hv).congr
  intro t
  unfold Wave.cross Wave.low
  dsimp only
  ring

lemma pair_trace (s : Smoothing n) {u v L H G : ℝ} {f g : ℝ → ℝ}
    (ha : a.wave.Scaled x f A u) (hb : b.wave.Scaled x g B v)
    (hu : u^2 = 1) (hv : v^2 = 1)
    (h₁ : Trace (fun t => a.H s (x,t)) H) (h₂ : Trace (fun t => b.H s (x,t)) G)
    (hp : Trace (fun t => a.wave.cross b.wave (x,t)) L) :
    Trace (fun t => a.T b s (x,t)) (H^2*(18*u)+G^2*(18*v)+L*(1-u*v)) := by
  have hb₁ := ha.lt hu (fun _ ht => a.solves ht)
  have hb₂ := hb.lt hv (fun _ ht => b.solves ht)
  obtain ⟨a₁,a₂⟩ := ha.angle
  obtain ⟨b₁,b₂⟩ := hb.angle
  have hc : Trace (fun t => 1 + a.wave.u (x,t)*b.wave.u (x,t) -
      a.wave.v (x,t)*b.wave.v (x,t)) (1-u*v) := by
    simpa using! (tendsto_const_nhds (x := (1:ℝ)) |>.add (a₁.mul b₁)).sub (a₂.mul b₂)
  exact (((h₁.pow 2).mul hb₁).add ((h₂.pow 2).mul hb₂)).add (hp.mul hc)

lemma Live.H_trace (hx : a.Live x i) (s : Smoothing n)
    (ha : a.wave.Centered x (a.ht i) A) : Trace (fun t => a.H s (x,t)) s.c := by
  have hu := Wave.remove_sq (f := fun t => a.wave.F (x,t)) ha.f
  have hp := a.positive _ hx.1
  have hc := s.pos
  have he := hu.div (hx.cap_trace s) (div_pos hp hc).ne'
  rw [show a.ht i / (a.ht i/s.c) = s.c by field_simp] at he
  exact he

lemma H_trace_off (h : a.wave.Centered x 0 A) (s : Smoothing n) {M : ℝ} (hm : 0 < M)
    (he : Trace (fun t => a.cap s (x,t)/t^2) M) :
    Trace (fun t => a.H s (x,t)) (A/M) := by
  exact trace_div_cancel (s := fun t => t^2) (f := fun t => a.wave.F (x,t))
    (g := fun t => a.cap s (x,t)) (fun _ ht => by dsimp; positivity)
    (by simpa using h.f) he hm

def bottom (a b : Profile n) (C x : ℝ) :=
  (36*C+2) * (a.merit b C x + b.merit a C x)

def BottomAt (a b : Profile n) (s : Smoothing n) (C x : ℝ) :=
  ∃ y, a.bottom b C x ≤ y ∧ Trace (fun t => a.T b s (x,t)) y

lemma Live.bottom (hx : a.Live x i) (h : a.admissible b) (s : Smoothing n)
    (hc : 0 < C) (hs : 18*s.c^2 ≤ 18*C^2+2*C) : a.BottomAt b s C x := by
  have hy := hx.opposite h
  obtain ⟨A,hA⟩ := hx.centered
  obtain ⟨B,hB⟩ := hy.centered
  obtain ⟨M,hM,he⟩ := hy.cap_trace s
  have ha := a.positive _ hx.1
  have hb := coefficient_pos hB
  have hm : a.ht i * M ≤ 1 := by
    apply le_of_tendsto (he.const_mul (a.ht i))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hx.opposite_cap h s ht
  have hk : a.ht i * B ≤ B/M := by
    rw [le_div_iff₀ hM]
    linarith only [mul_le_mul_of_nonneg_right hm hb.le]
  have hp := pair_trace s (hA.on ha) (hB.off hb) (by norm_num) (by norm_num)
    (hx.H_trace s hA) (H_trace_off hB s hM he) (cross_trace hA hB)
  refine ⟨_, ?_, hp⟩
  unfold Profile.bottom
  rw [hx.merit,hy.merit,add_zero]
  exact (tangent_bound hc hs (hx.weight_le hB) (mul_pos ha hb).le hk).trans_eq (by ring)

lemma quiet_bottom (hx : a.Quiet x) (hy : b.Quiet x) (s : Smoothing n) (C : ℝ) :
    a.BottomAt b s C x := by
  obtain ⟨A,hA⟩ := hx.centered
  obtain ⟨B,hB⟩ := hy.centered
  obtain ⟨L,hL,h₁⟩ := hx.cap_trace s
  obtain ⟨M,hM,h₂⟩ := hy.cap_trace s
  have hp := pair_trace s (hA.off (coefficient_pos hA)) (hB.off (coefficient_pos hB))
    (by norm_num) (by norm_num) (H_trace_off hA s hL h₁) (H_trace_off hB s hM h₂)
    (cross_trace hA hB)
  refine ⟨_,?_,hp⟩
  unfold bottom
  rw [hx.merit,hy.merit]
  linarith only [sq_nonneg (A/L),sq_nonneg (B/M)]

lemma bottom_at (h : a.admissible b) (s : Smoothing n)
    (hc : 0 < C) (hs : 18*s.c^2 ≤ 18*C^2+2*C)
    (ha : a.RegularAt x) (hb : b.RegularAt x) : a.BottomAt b s C x := by
  rcases ha with hx | ⟨i,hx⟩
  · rcases hb with hy | ⟨j,hy⟩
    · exact quiet_bottom hx hy s C
    obtain ⟨y,h₁,h₂⟩ := hy.bottom h.swap s hc hs
    refine ⟨y, ?_, ?_⟩
    · unfold bottom at *
      rw [add_comm (a.merit b C x)]
      exact h₁
    exact h₂.congr (fun t => T_swap b a s (x,t))
  exact hx.bottom h s hc hs

end Profile

end RankCompetition.NR01.Transfer
