import KSFullCoreSpin
import Mathlib.Tactic.FieldSimp

namespace KSClifford.System
open Finset
variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System K I N)

theorem dot_swap (x y : I → K) : F.dot x y = F.dot y x := by
  rw [dot,dot]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem dot_s (x y z : I → K) : F.dot x (y - z) = F.dot x y - F.dot x z := by
  simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_a (x y z : I → K) : F.dot x (y + z) = F.dot x y + F.dot x z := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_m (x y : I → K) (s : K) : F.dot x (s • y) = s * F.dot x y := by
  simp only [dot, Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

def flipV (w x : I → K) := x - (2 * F.dot w x / F.dot w w) • w

theorem fixes (w x : I → K) (h : F.dot x w = 0) : F.flipV w x = x := by
  rw [flipV,F.dot_swap w x,h,mul_zero,zero_div,zero_smul,sub_zero]

theorem preserves (w x y : I → K) (h : F.dot w w ≠ 0) :
    F.dot (F.flipV w x) (F.flipV w y) = F.dot x y := by
  rw [flipV,flipV,dot_s,dot_m,F.dot_swap _ y,dot_s,dot_m,F.dot_swap (x - (2*F.dot w x/F.dot w w) • w) w,dot_s,dot_m,
    F.dot_swap y x,F.dot_swap y w]
  field_simp
  ring

theorem add_send (x y : I → K) (hx : F.dot x x = 1) (hy : F.dot y y = 1)
    (hn : F.dot (x+y) (x+y) ≠ 0) : F.flipV (x+y) x = -y := by
  have e : 2 * F.dot (x+y) x = F.dot (x+y) (x+y) := by
    rw [dot_a,F.dot_swap (x+y) x,dot_a,F.dot_swap (x+y) y,dot_a,hx,hy,F.dot_swap y x]
    ring
  rw [flipV,e,div_self hn,one_smul]
  abel

theorem sub_send (x y : I → K) (hx : F.dot x x = 1) (hy : F.dot y y = 1)
    (hn : F.dot (x-y) (x-y) ≠ 0) : F.flipV (x-y) x = y := by
  have e : 2 * F.dot (x-y) x = F.dot (x-y) (x-y) := by
    rw [dot_s,F.dot_swap (x-y) x,dot_s,F.dot_swap (x-y) y,dot_s,hx,hy,F.dot_swap y x]
    ring
  rw [flipV,e,div_self hn,one_smul]
  abel

theorem neg_send (y : I → K) (hy : F.dot y y = 1) : F.flipV y (-y) = y := by
  have h : F.dot y (-y) = -1 := by
    rw [←neg_one_smul K y,dot_m,hy,mul_one]
  rw [flipV,h,hy,div_one,mul_neg_one,neg_smul,two_smul]
  abel

def twiceV (u v x : I → K) := F.flipV v (F.flipV u x)

theorem twicePres (u v : I → K) (hu : F.dot u u ≠ 0) (hv : F.dot v v ≠ 0) (x y : I → K) :
    F.dot (F.twiceV u v x) (F.twiceV u v y) = F.dot x y := by
  rw [twiceV,twiceV,F.preserves _ _ _ hv,F.preserves _ _ _ hu]

variable [CharZero K]

/-- Two reflections suffice. A side direction handles the null sum
case, without changing the parity of the word. -/
theorem pair (x y z : I → K) (hx : F.dot x x = 1) (hy : F.dot y y = 1)
    (hz : F.dot z z = 1) (hyz : F.dot y z = 0) :
    ∃ u v, F.dot u u ≠ 0 ∧ F.dot v v ≠ 0 ∧ F.twiceV u v x = y ∧
     ∀ p, F.dot p x = 0 → F.dot p y = 0 → F.dot p z = 0 → F.twiceV u v p = p := by
  by_cases h : F.dot (x+y) (x+y) = 0
  · have e : F.dot (x-y) (x-y) ≠ 0 := by
      have k : F.dot (x-y) (x-y) + F.dot (x+y) (x+y) = (4:K) := by
        rw [dot_s,F.dot_swap (x-y) x,dot_s,F.dot_swap (x-y) y,dot_s,
            dot_a,F.dot_swap (x+y) x,dot_a,F.dot_swap (x+y) y,dot_a,hx,hy]
        ring
      rw [h,add_zero] at k
      rw [k]
      norm_num
    refine ⟨x-y,z,e,by rw [hz]; exact one_ne_zero,?_,?_⟩
    · rw [twiceV,F.sub_send _ _ hx hy e,F.fixes _ _ hyz]
    · intro p px py pz
      rw [twiceV,F.fixes (x-y) p (by rw [F.dot_s,px,py,sub_self]),F.fixes _ _ pz]
  · refine ⟨x+y,y,h,by rw [hy]; exact one_ne_zero,?_,?_⟩
    · rw [twiceV,F.add_send _ _ hx hy h,F.neg_send _ hy]
    · intro p px py _
      rw [twiceV,F.fixes (x+y) p (by rw [F.dot_a,px,py,add_zero]),F.fixes _ _ py]

end KSClifford.System
