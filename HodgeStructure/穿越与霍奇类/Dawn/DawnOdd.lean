import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace LocalArity
variable {h : ℕ} [NeZero h]

def shortWord (a : ZMod h → ℤ) := ∀ j, -1 ≤ a j ∧ a j ≤ 1

def secondDiff (a : ZMod h → ℤ) (j : ZMod h) : ℤ :=
  a j - 2*a (j-1) + a (j-1-1)

def tiltAction (tilt : Bool) (z : ZMod h → ℤ) (j : ZMod h) : ℤ :=
  if tilt then 3*(2*z j + z (j-1)) else 9*z j

omit [NeZero h] in
theorem diff_bound {a : ZMod h → ℤ} {t : ℤ} (ha : ∀ j, -t ≤ a j ∧ a j ≤ t) (j : ZMod h) :
    -4*t ≤ secondDiff a j ∧ secondDiff a j ≤ 4*t := by
  unfold secondDiff
  have := ha j
  have := ha (j-1)
  have := ha (j-1-1)
  omega

theorem tilt_bound {z : ZMod h → ℤ} {t : ℤ} {b : Bool}
    (ht : ∀ j, -4*t ≤ tiltAction b z j ∧ tiltAction b z j ≤ 4*t) :
    ∀ j, -4*t ≤ 3*z j ∧ 3*z j ≤ 4*t := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => (z j).natAbs)
    Finset.univ_nonempty
  intro j
  have hv : (z j).natAbs ≤ (z i).natAbs := hi j (Finset.mem_univ _)
  have hw : (z (i-1)).natAbs ≤ (z i).natAbs := hi (i-1) (Finset.mem_univ _)
  have := ht i
  cases b <;> simp only [tiltAction,Bool.false_eq_true,ite_false,ite_true] at this <;> omega

omit [NeZero h] in
theorem odd_alternation (hh : Odd h) {z : ZMod h → ℤ} (hz : shortWord z)
    (hs : ∀ j, -1 ≤ 2*z j + z (j-1) ∧ 2*z j + z (j-1) ≤ 1) : z = 0 := by
  funext i
  change z i = 0
  by_contra hi
  have hd : ∀ j, z j ≠ 0 → z (j-1) = -z j := by
    intro j hj
    have := hz j
    have := hz (j-1)
    have := hs j
    omega
  have hstep : ∀ n : ℕ, z (i-n) = (-1)^n*z i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : z (i-n) ≠ 0 := by rw [ih]; exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hi
      rw [Nat.cast_succ,←sub_sub,hd _ hn,ih,pow_succ]
      ring
  have he := hstep h
  rw [ZMod.natCast_self,sub_zero,hh.neg_one_pow] at he
  omega


theorem tilt_zero (hh : Odd h) {b : Bool} {z : ZMod h → ℤ}
    (ht : ∀ j, -4 ≤ tiltAction b z j ∧ tiltAction b z j ≤ 4) : z = 0 := by
  have hz := tilt_bound (t:=1) ht
  cases b
  · funext j
    have := ht j
    change z j = 0
    simp only [tiltAction,Bool.false_eq_true,ite_false] at this
    omega
  apply odd_alternation hh
  · intro j
    have := hz j
    omega
  intro j
  have := ht j
  simp only [tiltAction,ite_true] at this
  omega

def linearWord (a b c : ZMod h → ℤ) : ZMod h → ℤ := fun j => 2*(a j-c j)+(b j-c j)

theorem common_word (hh : Odd h) {b : Bool} {u v w : ZMod h → ℤ}
    (hu : shortWord u) (hv : shortWord v) (hw : shortWord w)
    (eq : ∀ j, secondDiff (u-w) j + tiltAction b (linearWord u v w) j = 0) :
    u = w ∧ v = w := by
  have bound : ∀ t : ℤ, (∀ j, -t ≤ (u-w) j ∧ (u-w) j ≤ t) →
      ∀ j, -4*t ≤ tiltAction b (linearWord u v w) j ∧ tiltAction b (linearWord u v w) j ≤ 4*t := by
    intro t ht j
    have := diff_bound ht j
    have := eq j
    omega
  have hvw : ∀ j, -2 ≤ (u-w) j ∧ (u-w) j ≤ 2 := by
    intro j
    have := hu j
    have := hw j
    rw [Pi.sub_apply]
    omega
  have h1 : shortWord (u-w) := by
    intro j
    have := hu j
    have := hv j
    have := hw j
    have hcol := tilt_bound (bound 2 hvw) j
    unfold linearWord at hcol
    rw [Pi.sub_apply]
    omega
  have ha : linearWord u v w = 0 := tilt_zero hh (bound 1 h1)
  have hj : ∀ j, u j = w j ∧ v j = w j := by
    intro j
    have := hu j
    have := hv j
    have := hw j
    have hz : 2*(u j-w j)+(v j-w j) = 0 := congrFun ha j
    omega
  exact ⟨funext fun j => (hj j).1,funext fun j => (hj j).2⟩

end LocalArity
