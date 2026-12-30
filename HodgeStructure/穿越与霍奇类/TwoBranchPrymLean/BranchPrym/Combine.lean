import BranchPrym.Trace
import BranchPrym.F19
import BranchPrym.F31

namespace BranchPrym
variable {R : Type} [Lean.Grind.CommRing R]
attribute [local instance] Lean.Grind.Semiring.natCast

def trace_part (x : Nat → R) (cols : List Nat) := -ev x (fun _ => 1) cols

def det_part (x : Nat → R) (D cols : List Nat) := ev x (fun i => D.count i) cols

theorem derivative_eq (p s : Nat) (D : List Nat) (x : Nat → R) (cols : List Nat)
    (hp : (Nat.cast p : R)=0) (hn : 0 < p) :
    ev x (target p s D) cols =
      6*trace_part x cols - Nat.cast s*det_part x D cols := by
  unfold trace_part det_part
  have h1 := congrArg (fun m : Nat => (Nat.cast m : R)) (Nat.sub_add_cancel hn)
  have h2 : (Nat.cast (p-1) : R) = -1 := by grind
  induction cols with
  | nil => simp only [ev]; grind
  | cons i t ih =>
    unfold target at *
    simp only [ev] at *
    grind

theorem two_markers (e s t u q I D J E : R)
    (h : e*e=0) (hd : D=q^3*(1+u*e))
    (hi : D * I = (s+t*e)^6)
    (he : E=q^3*(1+u*(-e))) (hj : E*J=(s+t*(-e))^6) :
    q^3*(I-J)=(2*s^5*(6*t-s*u))*e := by
  have left := marker e s t u q I D h hd hi
  have right := marker (-e) s t u q J E (by grind) he hj
  unfold coefficient at *
  have split : q^3*(I-J)=q^3*I-q^3*J := by grind
  rw [split,left,right]
  grind

theorem first_marker (x : Nat → R) (b e q I D J E t u : R)
    (hp : (Nat.cast 3 : R)=0) (fit : fits x b (List.range 22) q19rows)
    (ht : t=trace_part x (List.range 22))
    (hu : u=det_part x q19divisor (List.range 22))
    (h : e*e=0) (hd : D=q^3*(1+u*e))
    (hi : D * I = (2+t*e)^6)
    (he : E=q^3*(1+u*(-e))) (hj : E*J=(2+t*(-e))^6) :
    q^3*(I-J) = -e := by
  have h1 := q19derivative x b hp fit
  rw [derivative_eq _ _ _ x _ hp (by decide), ← ht, ← hu] at h1
  have hz : (2:R)*2^5*(6*t-2*u) = -1 := by grind
  rw [two_markers e 2 t u q I D J E h hd hi he hj, hz]
  grind

theorem second_marker (x : Nat → R) (b e q I D J E t u : R)
    (hp : (Nat.cast 5 : R)=0) (fit : fits x b (List.range 26) q31rows)
    (ht : t=trace_part x (List.range 26))
    (hu : u=det_part x q31divisor (List.range 26))
    (h : e*e=0) (hd : D=q^3*(1+u*e))
    (hi : D * I = (4+t*e)^6)
    (he : E=q^3*(1+u*(-e))) (hj : E*J=(4+t*(-e))^6) :
    q^3*(I-J) = -e := by
  have h1 := q31derivative x b hp fit
  rw [derivative_eq _ _ _ x _ hp (by decide), ← ht, ← hu] at h1
  have hz : (2:R)*4^5*(6*t-4*u) = -1 := by grind
  rw [two_markers e 4 t u q I D J E h hd hi he hj, hz]
  grind
end BranchPrym
