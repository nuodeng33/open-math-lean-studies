module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The signed scalar equation in Section 6.7.
    The two functions are evaluated after choosing the sign. In particular
    the proof does not assume that the high coefficients are fixed in v. -/
namespace JetWords.LowPlane
open Set
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def residual (a b c δ : ℝ) (t u : ℝ → ℝ) (v : ℝ) : ℝ :=
  v^53 + t v * b * v + δ * a * u v * v^2 - δ*c

structure Window (b : ℝ) (t u : ℝ → ℝ) : Prop where
  bounds : ∀ v ∈ Icc (1/64 : ℝ) 2,
    t v * b ≤ 0 ∧ 16/100 < |t v| ∧ |t v| < 27/100 ∧ 17/100 < u v ∧ u v < 1
  slopes : ∀ v ∈ Icc (1/64 : ℝ) 2, ∃ T U : ℝ,
    HasDerivAt t T v ∧ HasDerivAt u U v ∧
    |v*T| < 1/(2:ℝ)^79 ∧ |v*U| < 1/(2:ℝ)^79

private theorem signed_choice (a c : ℝ) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      (1/1024 ≤ |c| → δ*c = |c|) ∧ (|c| < 1/1024 → δ*a = -|a|) := by
  by_cases h : 1/1024 ≤ |c|
  · by_cases hc : 0 ≤ c
    · exact ⟨1, Or.inl rfl, fun _ => by rw [one_mul,abs_of_nonneg hc],
        fun k => (not_lt.mpr h k).elim⟩
    · exact ⟨-1, Or.inr rfl, fun _ => by rw [neg_one_mul,abs_of_neg (lt_of_not_ge hc)],
        fun k => (not_lt.mpr h k).elim⟩
  · by_cases ha : 0 ≤ a
    · exact ⟨-1, Or.inr rfl, fun k => (h k).elim,
        fun _ => by rw [neg_one_mul,abs_of_nonneg ha]⟩
    · exact ⟨1, Or.inl rfl, fun k => (h k).elim,
        fun _ => by rw [one_mul,abs_of_neg (lt_of_not_ge ha),neg_neg]⟩

private theorem times_unit {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem small_low_terms {a b δ v T U : ℝ}
    (hδ : δ*a = -|a|) (edge : |a| = 1 ∨ |b| = 1) (hv : 1/2 ≤ v)
    (htb : T*b ≤ 0) (ht : 16/100 < |T|) (hu : 17/100 < U) :
    T*b*v + δ*a*U*v^2 ≤ -(1/25 : ℝ) := by
  have vp : 0 < v := by linarith
  have up : 0 < U := by linarith
  have left := mul_nonpos_of_nonpos_of_nonneg htb vp.le
  have right : δ*a*U*v^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hδ.le.trans (neg_nonpos.mpr (abs_nonneg _))) up.le)
      (sq_nonneg v)
  rcases edge with ha|hb
  · rw [hδ, ha, neg_one_mul]
    have vv : 1/4 ≤ v^2 := by nlinarith
    have := mul_le_mul hu.le vv (by norm_num) up.le
    linarith
  · have eq : |T| = -(T*b) := by
      calc |T| = |T*b| := by rw [abs_mul,hb,mul_one]
           _ = _ := abs_of_nonpos htb
    have := mul_le_mul ht.le hv (by norm_num) (abs_nonneg _)
    rw [eq] at this
    linarith

private theorem deriv_formula {t u : ℝ → ℝ} {v T U : ℝ}
    (a b c δ : ℝ) (ht : HasDerivAt t T v) (hu : HasDerivAt u U v) :
    ∃ d : ℝ, HasDerivAt (residual a b c δ t u) d v ∧
      v*d = 51*v^53 - t v*b*v + 2*(δ*c) + ((v*T)*b)*v +
        ((v*U)*(δ*a))*v^2 + 2*residual a b c δ t u v := by
  have first := (hasDerivAt_pow 53 v).add ((ht.mul_const b).mul (hasDerivAt_id' v))
  have all := (first.add ((hu.const_mul (δ*a)).mul (hasDerivAt_pow 2 v))).sub_const (δ*c)
  refine ⟨_,all,?_⟩
  unfold residual
  norm_num
  ring

private theorem derivative_error {v x y T U : ℝ}
    (hp : 0 ≤ v) (hv : v ≤ 2) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ht : |v*T| < 1/(2:ℝ)^79) (hu : |v*U| < 1/(2:ℝ)^79) :
    -(1/1024 : ℝ) < ((v*T)*x)*v + ((v*U)*y)*v^2 := by
  have first : |((v*T)*x)*v| ≤ (1/2^79)*1*2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul (mul_le_mul ht.le hx (abs_nonneg _) (by positivity)) hv hp (by positivity)
  have second : |((v*U)*y)*v^2| ≤ (1/2^79)*1*4 := by
    have vv : v^2 ≤ 4 := by nlinarith
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)]
    exact mul_le_mul (mul_le_mul hu.le hy (abs_nonneg _) (by positivity)) vv (sq_nonneg v) (by positivity)
  linarith only [(abs_le.mp first).1, (abs_le.mp second).1]

/-- The simple root can be chosen after the branch and the sign
    have been fixed, even though both slopes vary with the scale. -/
theorem signed_scale {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (edge : |a| = 1 ∨ |b| = 1 ∨ |c| = 1)
    (t u : ℝ → ℝ → ℝ) (hw : ∀ δ, δ = 1 ∨ δ = -1 → Window b (t δ) (u δ)) :
    ∃ δ v d : ℝ, (δ = 1 ∨ δ = -1) ∧ v ∈ Ioo (1/64 : ℝ) 2 ∧
      residual a b c δ (t δ) (u δ) v = 0 ∧
      HasDerivAt (residual a b c δ (t δ) (u δ)) d v ∧ 0 < d := by
  obtain ⟨δ,hs,big,small⟩ := signed_choice a c
  have h := hw δ hs
  have hδ : |δ| = 1 := by rcases hs with h|h <;> simp [h]
  have ac := times_unit hδ.le ha
  have cc := times_unit hδ.le hc
  have lc : |δ*c| = |c| := by rw [abs_mul,hδ,one_mul]
  let g := residual a b c δ (t δ) (u δ)
  have continuity : ContinuousOn g (Icc (1/64) 2) := by
    intro v hv
    obtain ⟨T,U,ht,hu,_,_⟩ := h.slopes v hv
    obtain ⟨_,hd,_⟩ := deriv_formula a b c δ ht hu
    exact hd.continuousAt.continuousWithinAt
  have right : 0 < g 2 := by
    obtain ⟨_,_,tt,tu,uu⟩ := h.bounds 2 (by constructor <;> norm_num)
    have tb := times_unit (show |t δ 2| ≤ 1 by linarith) hb
    have ua := times_unit ac (show |u δ 2| ≤ 1 by rw [abs_le]; constructor <;> linarith)
    change 0 < (2:ℝ)^53 + t δ 2*b*2 + δ*a*u δ 2*2^2 - δ*c
    linarith only [(abs_le.mp tb).1, (abs_le.mp ua).1, (abs_le.mp cc).2]

  have edge_small (q : |c| < 1/1024) : |a| = 1 ∨ |b| = 1 := by
    rcases edge with u|u|u
    · exact Or.inl u
    · exact Or.inr u
    · linarith
  have lower : ∃ r : ℝ, 1/64 ≤ r ∧ r ≤ 2 ∧ g r < 0 ∧ (|c| < 1/1024 → 1/2 ≤ r) := by
    rcases le_or_gt (1/1024) |c| with q|q
    · obtain ⟨htb,_,_,tu,uu⟩ := h.bounds (1/64) (by constructor <;> norm_num)
      have ua := times_unit ac (show |u δ (1/64)| ≤ 1 by rw [abs_le]; constructor <;> linarith)
      refine ⟨1/64,le_rfl,by norm_num,?_,fun e => (not_lt.mpr q e).elim⟩
      unfold g residual
      linarith only [htb,(abs_le.mp ua).2,big q,q]
    · obtain ⟨htb,ht,_,hu,_⟩ := h.bounds (1/2) (by constructor <;> norm_num)
      have bound := small_low_terms (small q) (edge_small q) (show (1/2:ℝ) ≤ 1/2 from le_rfl)
        htb ht hu
      refine ⟨1/2,by norm_num,by norm_num,?_,fun _ => le_rfl⟩
      have sign := (abs_lt.mp (lc.trans_lt q)).1
      unfold g residual
      linarith only [bound,sign]
  obtain ⟨r,lr,rr,gl,half⟩ := lower
  obtain ⟨v,⟨vl,vr⟩,gv⟩ := intermediate_value_Ioo rr
    (continuity.mono (Icc_subset_Icc_left lr)) (show 0 ∈ Ioo (g r) (g 2) from ⟨gl,right⟩)
  have proper : v ∈ Icc (1/64 : ℝ) 2 := ⟨lr.trans vl.le,vr.le⟩
  have vp : 0 < v := by linarith
  obtain ⟨T,U,ht,hu,et,eu⟩ := h.slopes v proper
  obtain ⟨d,hd,eq⟩ := deriv_formula a b c δ ht hu
  refine ⟨δ,v,d,hs,⟨lr.trans_lt vl,vr⟩,gv,hd,?_⟩
  change residual a b c δ (t δ) (u δ) v = 0 at gv
  rw [gv] at eq
  have err := derivative_error (v:=v) (x:=b) (y:=δ*a) (T:=T) (U:=U) vp.le vr.le hb ac et eu
  obtain ⟨htb,mt,_,mu,_⟩ := h.bounds v proper
  have neg := mul_nonpos_of_nonpos_of_nonneg htb vp.le
  suffices 0 < v*d from pos_of_mul_pos_right this vp.le
  rcases le_or_gt (1/1024) |c| with q|q
  · linarith only [eq,err,neg,big q,q,pow_pos vp 53]
  · have bound := small_low_terms (small q) (edge_small q) ((half q).trans vl.le) htb mt mu
    have sign := (abs_lt.mp (lc.trans_lt q)).1
    unfold residual at gv
    linarith only [eq,err,neg,bound,sign,gv]

#print axioms signed_scale
end
end JetWords.LowPlane
