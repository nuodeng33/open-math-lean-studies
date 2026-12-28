module
public import NineJet

/-! Integer checks, with one half as the common Lipschitz bound.
The inverse approximations occur only in the certificates. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

open _root_.MultiplicationBudget.Nine.Dyadic
open Filter Topology

abbrev ZMat := Ix → ZVec
def preI (R : ZMat) : RI 31 := fun i j => I.point (R i j)
def linear (R : ZMat) : RM 31 := Matrix.of fun i j => realOf (R i j)
def residual (f : QBox) : QBox := fun i => f i + -(unitI (given i))
def guardBox (c : ZVec) : I :=
  let x := spread c (2*size)
  x 29 + unitI 2 * x 23 * x 15 + -(unitI 3 * x 21 * x 15) +
    -(unitI 3 * x 13 * x 23) + unitI 4 * x 21 * x 13

structure Checks (c : ZVec) (R : ZMat) (J : RI 31) (f : QBox) : Prop where
  slopes : ∀ i j, (enclosure c i).slope j = J i j
  centre : ∀ i, centreValue c i = f i
  jac : ∀ i, rowBound (errI (preI R) J i) ≤ 2^511
  displacement : ∀ i, (dotI (preI R i) (residual f)).bound ≤ 2^284
  pre : ∀ i, rowBound (preI R i) ≤ 2^620
  guard : 0 < (guardBox c).lo ∨ (guardBox c).hi < 0

variable {c : ZVec} {R : ZMat} {J : RI 31} {f : QBox}

lemma size_pos : 0 < realOf size := div_pos (by exact_mod_cast (show (0:ℤ) < size by decide)) I.scale_pos

lemma size_twice : realOf (2*size) = 2*realOf size := by
  unfold realOf
  push_cast
  ring

lemma le_size {x : Vec} (hx : ‖x‖ ≤ realOf size) : x ∈ inside (2*size) := by
  change ‖x‖ ≤ realOf (2*size)
  rw [size_twice]
  linarith [size_pos]

lemma Checks.valid (a : Checks c R J f) (x : Vec) (hx : ‖x‖ ≤ realOf size) :
    delta (unpack c + x) ≠ 0 := by
  have h := fun i => spread_mem c (2*size) i x (le_size hx)
  have m : (guardBox c).Mem (delta (unpack c + x)) := by
    unfold delta
    simp only [sub_eq_add_neg]
    have m2 := unitI_mem 2
    have m3 := unitI_mem 3
    have m4 := unitI_mem 4
    norm_num at m2 m3 m4
    exact ((((h 29).add ((m2.mul (h 23)).mul (h 15))).add
      ((m3.mul (h 21)).mul (h 15)).neg).add
        ((m3.mul (h 13)).mul (h 23)).neg).add ((m4.mul (h 21)).mul (h 13))
  intro he
  rw [he] at m
  unfold I.Mem at m
  rw [mul_zero] at m
  rcases a.guard with ha|ha
  · exact not_lt_of_ge m.1 (by exact_mod_cast ha)
  exact not_lt_of_ge m.2 (by exact_mod_cast ha)

lemma Checks.covers (a : Checks c R J f) (i : Ix) :
    Covers (inside (2*size)) (⟨(enclosure c i).val,J i⟩ : Jet 31) (fun x => action c x i) := by
  rw [←show (enclosure c i).slope = J i from funext (a.slopes i)]
  exact action_cover _ _

lemma Checks.start (a : Checks c R J f) :
    ∃ x : Vec, ‖x‖ ≤ realOf size ∧ action c x = label := by
  refine roots_of_raw (action c) label (fun i => (enclosure c i).val) (residual f)
    (preI R) J (linear R) size 0 (2^284) (2^620) (2^511)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (fun i j => I.mem_point _) ?_ ?_ a.jac a.displacement a.pre label ?_
  · intro i
    have hh := a.covers i
    exact ⟨fun x hx => hh.value x (le_size hx),
      fun x hx y hy => hh.secant x (le_size hx) y (le_size hy)⟩
  · intro i
    unfold residual
    rw [←a.centre]
    rw [sub_eq_add_neg]
    exact (centre_mem _ _).add (unitI_mem _).neg
  intro i
  simp

lemma Checks.lip (a : Checks c R J f) {x y : Vec}
    (hx : x ∈ inside (2*size)) (hy : y ∈ inside (2*size)) :
    ‖(x - lin (linear R) (action c x)) - (y - lin (linear R) (action c y))‖ ≤
      (1/2:ℝ) * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hh := change_bound (R := linear R) (r := preI R) (fun i j => I.mem_point _)
    a.covers x y 0 hx hy i
  rw [sub_zero,sub_zero,dist_eq_norm] at hh
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply (div_le_iff₀ I.scale_pos).mpr
  have t := a.jac i
  have g : ((2^511:ℤ):ℝ) = (1/2:ℝ)*scale := by norm_num [scale]
  rw [←g]
  exact_mod_cast t

#print axioms Checks.valid
#print axioms Checks.start
#print axioms Checks.lip
end
end MultiplicationBudget.Nine
