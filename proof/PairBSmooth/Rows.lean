module

public import MeanPair.SmoothRows
public import PairRows.Main
public import PairPrefix.Main

/-! PAIR-CHARTS. Polynomial row operations and regular normalization are smooth before evaluating the head residual. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open MeanPair PairPrefix

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}
    {f g : Y → ℝ[X]} {p : Y → Base} {b c d e : Y → ℝ} {n : ℕ}

lemma smooth_read (v : Y → PairPrefix.Coeff n) (h : ContDiffAt ℝ 1 v x) :
    Smooth x (fun y => fromVec n (v y)) := by
  intro i
  by_cases hi : i < n+1
  · have eq (y : Y) : (fromVec n (v y)).coeff i = v y ⟨i,hi⟩ := fromVec_get n _ ⟨i,hi⟩
    simp only [eq]
    exact contDiffAt_pi.mp h _
  have eq (y : Y) : (fromVec n (v y)).coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt ((fromVec_cap _ _).trans_lt (by omega))
  simp only [eq]
  exact contDiffAt_const

lemma smooth_C (h : ContDiffAt ℝ 1 b x) : Smooth x (fun i => C (b i)) := by
  simpa only [mul_one] using (smooth_fixed (x := x) 1).cmul h

lemma smooth_power (h : Smooth x f) (n : ℕ) : Smooth x (fun i => f i^n) := by
  induction n with
  | zero => simpa only [pow_zero] using smooth_fixed (x := x) 1
  | succ n ih => simp only [pow_succ];exact ih.mul h

lemma smooth_translate (hf : Smooth x f) (hb : ContDiffAt ℝ 1 b x)
    (he : ∀ i, (f i).natDegree ≤ n) : Smooth x (fun y => taylor (b y) (f y)) := by
  have h := (smooth_fixed (x := x) X).add (smooth_C hb)
  have e : (fun z => taylor (b z) (f z)) =
      fun z => ∑ i : Fin (n+1), C ((f z).coeff i.val)*(X+C (b z))^i.val := by
    funext z
    conv_lhs => arg 2;rw [←fromVec_vec (he z)]
    simp only [fromVec,ABCCommon.vec,map_sum,taylor_mul,taylor_C,taylor_X_pow]
  rw [e]
  intro i
  simp only [finsetSum_coeff]
  exact ContDiffAt.sum (fun j _ => ((smooth_power h j.val).cmul (hf j.val)) i)

lemma smooth_normal (hf : Smooth x f) (he : ∀ i, (f i).natDegree ≤ n)
    (h : (f x).coeff n ≠ 0) : Smooth x (fun y => normal n (f y)) := by
  have hd : ContDiffAt ℝ 1 (fun y => drift n (f y)) x :=
    ((((hf n).inv h).mul (hf (n-1))).div_const _).neg
  have hu : Smooth x (fun y => unit n (f y)) := by
    simp only [unit,smul_eq_C_mul]
    exact hf.cmul ((hf n).inv h)
  exact smooth_translate hu hd (fun i => (natDegree_smul_le ..).trans (he i))

lemma smooth_L (hp : ContDiffAt ℝ 1 p x) : Smooth x (fun y => L (p y)) :=
  ((smooth_fixed _).add ((smooth_fixed _).cmul (contDiffAt_pi.mp hp 0))).add
    ((smooth_fixed _).cmul (contDiffAt_pi.mp hp 1))

lemma smooth_H (hp : ContDiffAt ℝ 1 p x) : Smooth x (fun y => H (p y)) := by
  have hl := smooth_L hp
  have hj : Smooth x (fun y => Lp (p y)) :=
    (hl.add ((smooth_fixed _).cmul (contDiffAt_pi.mp hp 2))).add
      ((smooth_fixed _).cmul (contDiffAt_pi.mp hp 3))
  exact (hl.mul hj).add ((smooth_fixed _).cmul (contDiffAt_pi.mp hp 4))

lemma smooth_T (hp : ContDiffAt ℝ 1 p x) : Smooth x (fun y => T (p y)) := by
  have hl := smooth_L hp
  have ho : Smooth x (fun y => Ω (p y)) :=
    (((hl.mul (smooth_fixed _)).cmul (contDiffAt_pi.mp hp 5)).add
      ((hl.mul (smooth_fixed _)).cmul (contDiffAt_pi.mp hp 6))).add
      ((smooth_fixed _).cmul (contDiffAt_pi.mp hp 7))
  exact ((smooth_H hp).mul hl).sub ho

end
end MultiplicationBudget.PairBSmooth
