import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite terminal-value problems. A heavily weighted base and a geometric
time weight are used simultaneously. We minimise the fixed point residual
on a compact finite product; the strict decrease argument avoids an
infinite-history implicit assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset

abbrev Plane := ℝ × ℝ
abbrev Row := ℝ × ℝ × Plane
abbrev ListOf (n : ℕ) := Fin (n+1) → Row

variable {n : ℕ} {θ w : ℝ}

def close (w m : ℝ) (x y : Row) : Prop :=
  dist x.1 y.1 ≤ w*m ∧ dist x.2.1 y.2.1 ≤ w*m ∧ dist x.2.2 y.2.2 ≤ m

def gap (θ w : ℝ) (x y : ListOf n) : ℝ :=
  univ.sup' univ_nonempty (fun i =>
    max (dist (x i).1 (y i).1 / w)
      (max (dist (x i).2.1 (y i).2.1 / w) (dist (x i).2.2 (y i).2.2)) / θ^(i:ℕ))

theorem gap_le (ht : 0 < θ) (hw : 0 < w) {x y : ListOf n} {m : ℝ} :
    gap θ w x y ≤ m ↔ ∀ i : Fin (n+1), close w (m*θ^(i:ℕ)) (x i) (y i) := by
  simp only [gap, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  simp only [div_le_iff₀ (pow_pos ht i.val), max_le_iff,
    div_le_iff₀ hw, close, mul_comm w]

theorem close_gap (ht : 0 < θ) (hw : 0 < w) (x y : ListOf n) (i : Fin (n+1)) :
    close w (gap θ w x y * θ^(i:ℕ)) (x i) (y i) := (gap_le ht hw).mp le_rfl i

theorem gap_nonneg (ht : 0 < θ) (hw : 0 < w) (x y : ListOf n) : 0 ≤ gap θ w x y := by
  simpa only [Fin.val_zero, pow_zero, mul_one] using
    dist_nonneg.trans (close_gap ht hw x y 0).2.2

theorem gap_eq (ht : 0 < θ) (hw : 0 < w) {x y : ListOf n} (hg : gap θ w x y ≤ 0) :
    x = y := by
  funext i
  have hx := (gap_le ht hw).mp hg i
  simp only [close, zero_mul, mul_zero, dist_le_zero] at hx
  exact Prod.ext hx.1 (Prod.ext hx.2.1 hx.2.2)

theorem gap_continuous (θ w : ℝ) {D : Set (ListOf n)} {T : ListOf n → ListOf n}
    (ht : ContinuousOn T D) : ContinuousOn (fun x => gap θ w x (T x)) D := by
  unfold gap
  apply ContinuousOn.finset_sup'_apply
  intro i _
  have h : ContinuousOn (fun x : ListOf n => x i) D := (continuous_apply i).continuousOn
  have k := continuousOn_pi.mp ht i
  have t {X : Type} [MetricSpace X] {f g : ListOf n → X} (u : ContinuousOn f D)
      (v : ContinuousOn g D) : ContinuousOn (fun x => dist (f x) (g x)) D :=
    continuous_dist.comp_continuousOn (u.prodMk v)
  exact (((t h.fst k.fst).div_const w).sup (((t h.snd.fst k.snd.fst).div_const w).sup
    (t h.snd.snd k.snd.snd))).div_const _

theorem unique_fixed (ht : 0 < θ) (hw : 0 < w) {k : ℝ} (hk : k < 1)
    {D : Set (ListOf n)} {T : ListOf n → ListOf n}
    (hd : IsCompact D) (hne : D.Nonempty) (hm : MapsTo T D D) (hc : ContinuousOn T D)
    (hl : ∀ x ∈ D, ∀ y ∈ D, gap θ w (T x) (T y) ≤ k * gap θ w x y) :
    ∃! x, x ∈ D ∧ T x = x := by
  obtain ⟨x,hx,hmin⟩ := hd.exists_isMinOn hne (gap_continuous θ w hc)
  have h : gap θ w x (T x) ≤ gap θ w (T x) (T (T x)) := hmin (hm hx)
  have hfix : T x = x := (gap_eq ht hw
    (le_of_not_gt (fun hp => (not_lt.mpr (h.trans (hl x hx (T x) (hm hx))))
      (mul_lt_of_lt_one_left hp hk)))).symm
  refine ⟨x,⟨hx,hfix⟩,?_⟩
  rintro y ⟨hy,he⟩
  have z := hl y hy x hx
  rw [he,hfix] at z
  exact gap_eq ht hw (le_of_not_gt (fun hp => (not_lt.mpr z) (mul_lt_of_lt_one_left hp hk)))

end MAIS.CoinLine.Parity.History

