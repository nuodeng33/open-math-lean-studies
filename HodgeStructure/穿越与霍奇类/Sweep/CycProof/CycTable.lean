import CycLevels

/-! A two-slot invariant is an integral table on the sum, with zero augmentation.
    The full orbit sum is an ordinary integral convolution on that table. -/
namespace CycTable
open Finset CycGauge CycLevels
variable {N : ℕ} [NeZero N]

def conv (a b : Row N) : Row N := fun i => ∑ j, a j * b (i-j)
def delta (N : ℕ) : Row N := fun i => if i=0 then 1 else 0
def lift (a : Row N) (x y : ZMod N) : ℤ := a (x+y)
def norm (m : ZMod N → ZMod N → ℤ) (x y : ZMod N) : ℤ :=
  ∑ j, m (x+j) (y-j)

theorem invariant (m : ZMod N → ZMod N → ℤ) :
    ((∀ x y t, m (x+t) (y-t) = m x y) ∧ (∑ x, m x 0) = 0) ↔
    ∃ a : Row N, mass a = 0 ∧ lift a = m := by
  constructor
  · rintro ⟨h,hz⟩
    refine ⟨fun x => m x 0,hz,?_⟩
    funext x y
    simpa only [lift,sub_self] using h x y y
  · rintro ⟨a,hz,rfl⟩
    refine ⟨fun x y t => ?_,?_⟩
    · unfold lift
      congr 1
      abel
    · simpa [lift,mass] using hz

theorem trace (a b : Row N) :
    norm (fun x y => a x * b y) = lift (conv a b) := by
  funext x y
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun j => by
    change a (x+j)*b (y-j) = a (x+j)*b (x+y-(x+j))
    rw [show x+y-(x+j)=y-j by abel]

theorem comm (a b : Row N) : conv a b = conv b a := by
  funext i
  exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => by
    change a j * b (i-j) = b (i-j) * a (i-(i-j))
    rw [sub_sub_cancel,mul_comm]

theorem one (b : Row N) : conv (delta N) b = b := by
  funext i
  simp [conv,delta,ite_mul]

theorem right (a b : Row N) : conv a (diff b) = diff (conv a b) := by
  funext i
  simp only [conv,diff,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by rw [show i-x+1=i+1-x by abel]

theorem left (a b : Row N) : conv (diff a) b = diff (conv a b) := by
  rw [comm,right,comm b a]

theorem massConv (a b : Row N) : mass (conv a b) = mass a * mass b := by
  unfold mass conv
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ => rfl

theorem both {a b : Row N} (ha : mass a = 0) (hb : mass b = 0) :
    level 1 (conv a b) := by
  obtain ⟨c,rfl⟩ := (primitive _).mpr hb
  rw [right]
  apply move
  rw [base,massConv,ha,zero_mul]

theorem raiseRight {a b : Row N} {k : ℕ} (ha : level k a) (hb : mass b = 0) :
    level (k+1) (conv a b) := by
  obtain ⟨c,hc,rfl⟩ := ha
  induction k with
  | zero => exact both hc hb
  | succ k ih =>
    rw [Function.iterate_succ_apply',left]
    exact move ih

theorem allLevels {a : Row N} {k : ℕ} :
    level (k+1) a ↔ ∃ f b : Row N, level k f ∧ mass b=0 ∧ a = conv f b := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨diff^[k] c,diff (delta N),⟨c,hc,rfl⟩,zeroMass _,?_⟩
    rw [Function.iterate_succ_apply',comm,left,one]
  · rintro ⟨f,b,hf,hb,rfl⟩
    exact raiseRight hf hb

end CycTable
