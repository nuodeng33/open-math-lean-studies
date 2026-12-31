import CurveReduction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Explicit hyperbolic pairs, two per unordered edge. -/
namespace CurveTensor.Handle
variable {I V : Type*} [LinearOrder I] [Fintype I] [AddCommGroup V]

abbrev Pair (I : Type*) [LinearOrder I] := {p : I × I // p.1 < p.2}
abbrev Block := ℤ × ℤ × ℤ × ℤ
abbrev Ambient (I V : Type*) [LinearOrder I] := V × (Pair I → Block)

def bracket (a b : Block) : ℤ :=
  a.1 * b.2.2.1 + a.2.1 * b.2.2.2 - a.2.2.1 * b.1 - a.2.2.2 * b.2.1

theorem bracket_left (a b c : Block) :
    bracket (a + b) c = bracket a c + bracket b c := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]
  ring

theorem bracket_right (a b c : Block) :
    bracket a (b + c) = bracket a b + bracket a c := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]
  ring

theorem bracket_flip (a b : Block) : bracket a b = -bracket b a := by
  unfold bracket
  ring

theorem bracket_zero (a : Block) : bracket a a = 0 := by
  unfold bracket
  ring

def form (Q : V →+ V →+ ℤ) : Ambient I V →+ Ambient I V →+ ℤ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk'
      (fun b => Q a.1 b.1 + ∑ h, bracket (a.2 h) (b.2 h))
      (by intro b c
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, bracket_right,
            map_add, Finset.sum_add_distrib]
          abel))
    (by intro a b
        ext c
        simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, bracket_left, map_add, Finset.sum_add_distrib]
        abel)

theorem form_apply (Q : V →+ V →+ ℤ) (a b : Ambient I V) :
    form Q a b = Q a.1 b.1 + ∑ h, bracket (a.2 h) (b.2 h) := rfl

theorem form_alt {Q : V →+ V →+ ℤ} (h : ∀ a, Q a a = 0) (a : Ambient I V) :
    form Q a a = 0 := by
  simp [form_apply,h,bracket_zero]

theorem form_skew {Q : V →+ V →+ ℤ} (h : ∀ a, Q a a = 0)
    (a b : Ambient I V) : form Q a b = -form Q b a := by
  have hb := form_alt h (a + b)
  simp only [map_add, AddMonoidHom.add_apply, form_alt h, zero_add, add_zero] at hb
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact hb

def up (I : Type*) [LinearOrder I] : V →+ Ambient I V :=
  AddMonoidHom.inl _ _

def liftWords (x : I → V) : I → Ambient I V := up I ∘ x

def put (h : Pair I) (b : Block) : Ambient I V :=
  (0, Pi.single h b)

theorem base_orth (Q : V →+ V →+ ℤ) (h : Pair I) (a : V) (b : Block) :
    form Q (up I a) (put h b) = 0 := by
  change form Q (a,0) (0,Pi.single h b) = 0
  simp [form_apply,bracket]

theorem preserve (Q : V →+ V →+ ℤ) (a b : V) :
    form Q (up I a) (up I b) = Q a b := by
  change form (I := I) Q (a,0) (b,0) = Q a b
  simp [form_apply,bracket]

theorem block_pair (Q : V →+ V →+ ℤ) (i j : Pair I) (a b : Block) :
    form Q (put i a) (put j b) = if i = j then bracket a b else 0 := by
  rw [form_apply, show (put (V := V) i a).1 = 0 from rfl, map_zero,
      AddMonoidHom.zero_apply, zero_add, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j; simp [put]
    simp [put,h,bracket]
  · intro k _ h
    simp [put,h,bracket]
  · simp

end CurveTensor.Handle
