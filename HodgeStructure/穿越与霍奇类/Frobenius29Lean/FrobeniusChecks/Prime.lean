import Init

namespace FrobeniusChecks

abbrev Row := Nat × Nat × Nat × Nat

def scale (r : Row) (a : Nat) : Row :=
  (r.1*a%29,r.2.1*a%29,r.2.2.1*a%29,r.2.2.2*a%29)

def chi (a i x : Nat) : Nat := x ^ (2*(a*i%29)) % 59

def jacobi (a b i : Nat) : Nat :=
  ((List.range 59).foldl (fun y x => y + chi a i x * chi b i (x+58)) 0) % 59

def good (a b c i r : Nat) : Nat :=
  ((List.range 59).foldl (fun y x =>
    y + chi a i x * chi b i (x+58) * chi c i (x+59-r)) 0) % 59

def boundary (a b c d i m : Nat) : Nat :=
  (jacobi a b i + 4 ^ (i*m%29) * jacobi c d i) % 59

def trace (r : Row) (i v : Nat) : Nat :=
  let (a,b,c,d) := r
  if v < 57 then good a b c i (v+2)
  else if v < 86 then boundary a b c d i (v-57)
  else if v < 115 then boundary a c b d i (v-86)
  else boundary a d b c i (v-115)

def proj (r : Row) (i v : Nat) : Nat :=
  trace r i v * trace r (29-i) v % 59

def score (r : Row) (v : Nat) : Nat := proj r 3 v + 59 * proj r 4 v

def mask (r : Row) : Nat → Nat
| 0 => 0
| n+1 => mask r n ||| 2 ^ score r n

theorem member (r : Row) (x n : Nat) (hx : x < n) :
    (mask r n).testBit (score r x) = true := by
  induction n with
  | zero => exact False.elim ((Nat.not_lt_zero x) hx)
  | succ n ih =>
    rw [mask, Nat.testBit_or]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | h
    · rw [ih h]; rfl
    · subst x
      rw [Nat.testBit_two_pow_self, Bool.or_true]

theorem separated (r s : Row) (ok : mask r 144 &&& mask s 144 = 0)
    (x y : Fin 144) : score r x.val ≠ score s y.val := by
  intro eq
  have h := congrArg (fun v : Nat => v.testBit (score r x.val)) ok
  change (mask r 144 &&& mask s 144).testBit (score r x.val) =
    Nat.testBit 0 (score r x.val) at h
  rw [Nat.testBit_and, member r x.val 144 x.isLt, Nat.zero_testBit, eq,
    member s y.val 144 y.isLt] at h
  contradiction

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem row1 : mask (scale (1,2,7,19) 12) 144 &&& mask (1,2,7,19) 144 = 0 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem row2 : mask (scale (1,4,26,27) 12) 144 &&& mask (1,4,26,27) 144 = 0 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem row3 : mask (scale (1,4,5,19) 12) 144 &&& mask (1,7,24,26) 144 = 0 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem row4 : mask (scale (1,4,7,17) 6) 144 &&& mask (1,12,18,27) 144 = 0 := by
  decide +kernel

def Disjoint59 (r s : Row) : Prop :=
  ∀ x y : Fin 144, ¬(proj r 3 x.val = proj s 3 y.val ∧ proj r 4 x.val = proj s 4 y.val)

theorem disjoint_of_mask {r s : Row} (ok : mask r 144 &&& mask s 144 = 0) : Disjoint59 r s := by
  rintro x y ⟨h, k⟩
  apply separated r s ok x y
  unfold score
  rw [h, k]

theorem disjoint_all :
    Disjoint59 (scale (1,2,7,19) 12) (1,2,7,19) ∧
    Disjoint59 (scale (1,4,26,27) 12) (1,4,26,27) ∧
    Disjoint59 (scale (1,4,5,19) 12) (1,7,24,26) ∧
    Disjoint59 (scale (1,4,7,17) 6) (1,12,18,27) :=
  ⟨disjoint_of_mask row1, disjoint_of_mask row2, disjoint_of_mask row3, disjoint_of_mask row4⟩

end FrobeniusChecks
