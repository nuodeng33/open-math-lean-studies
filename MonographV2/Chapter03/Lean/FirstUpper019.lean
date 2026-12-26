import NW019S.Prepare
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The original coordinates are d, x, f, h, v, u, t, s, r, c.
We use the first five unmodified packed generators. The three lowest
linear equations have determinant x²D up to sign. Row 4, after subtracting
a multiple of row 0, has coefficient xA on t and coefficient −9x on c. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

abbrev Terms := List (ℕ × ℕ)
def raw (i : ℕ) := unpackSPoly 2502 (orig.getD i 0)
def len : ℕ → ℕ
  | 1 => 26
  | 2 => 26
  | 3 => 34
  | 4 => 48
  | _ => 0
def baseTerms (i : ℕ) := (raw i).take (len i)

variable {K : Type} [Field K]
def row (z : ℕ → K) (i : ℕ) := evalSPoly 10 z (raw i)
def low (z : ℕ → K) (i : ℕ) := evalSPoly 5 z (baseTerms i)

private theorem shrink (z : ℕ → K) : ∀ n j k, mkeyExpsLe n 31 k=true →
    evalMKey z (n+5) j k = evalMKey z n j k
  | 0,j,k,h => by
      have hk : k=0 := by simpa [mkeyExpsLe] using h
      rw [hk,evalMKey_zero,evalMKey_zero]
  | n+1,j,k,h => by
      rw [mkeyExpsLe,Bool.and_eq_true] at h
      change z j^(k%32)*evalMKey z (n+5) (j+1) (k/32) =
        z j^(k%32)*evalMKey z n (j+1) (k/32)
      rw [shrink z n (j+1) (k/32) h.2]

private theorem shrink_poly (z : ℕ → K) : ∀ p : Terms, allExpsLe 5 31 p=true →
    evalSPoly 10 z p=evalSPoly 5 z p
  | [],_ => rfl
  | (k,c)::p,h => by
      rw [allExpsLe,Bool.and_eq_true] at h
      change (c:K)*evalMKey z 10 0 k+evalSPoly 10 z p =
        (c:K)*evalMKey z 5 0 k+evalSPoly 5 z p
      rw [show evalMKey z 10 0 k=evalMKey z 5 0 k from shrink z 5 0 k h.1,shrink_poly z _ h.2]

private theorem isolate (z : ℕ → K) (i : ℕ) (p : Terms)
    (h : raw i=baseTerms i ++ p) (hs : allExpsLe 5 31 (baseTerms i)=true) :
    row z i=low z i+evalSPoly 10 z p := by
  rw [row,h,evalSPoly_append,shrink_poly z _ hs]
  rfl

def E (z : ℕ → K) :=
  22*z 0*z 3 + 11*z 1*z 3 + 25*z 3 + 4*z 0^2 + 4*z 0*z 1 + 14*z 0 +
  11*z 2*z 4 + 11*z 1^2 + 7*z 1 + 12

def A (z : ℕ → K) := 11*z 3 + 4*z 0 + 11*z 1 + 7
def D (z : ℕ → K) := 11*z 3 + 4*z 0 + 8*z 2 + 8*z 4 + 2*z 1 + 7
def B (z : ℕ → K) := low z 3 + 5*(low z 1 + low z 2)
def C (z : ℕ → K) (s r : K) :=
  low z 4 + z 6 * z 1 * A z - 4*z 1*s + 2*s*r

theorem original0 (z : ℕ → K) : row z 0 = E z := by
  have h : raw 0 = [(0,12),(1,14),(2,4),(32,7),(33,4),(64,11),(32768,25),(32769,22),
      (32800,11),(1049600,11)] := by decide +kernel
  rw [row,h]
  norm_num [evalSPoly,evalMKey,E]
  ring

theorem original3 (z : ℕ → K) : row z 3 =
    low z 3+(D z-5*z 2-5*z 4)*z 5+5*z 1*(z 7+z 8) := by
  rw [isolate z 3 [(33554432,7),(33554433,4),(33554464,2),(33555456,3),
      (33587200,11),(34603008,3),(34359738400,5),(1099511627808,5)]
      (by decide +kernel) (by decide +kernel)]
  norm_num [evalSPoly,evalMKey,D]
  ring

variable [CharP K 31]

theorem original1 (z : ℕ → K) : row z 1 = low z 1+z 2*z 5-z 1*z 7 := by
  rw [isolate z 1 [(33555456,1),(34359738400,30)] (by decide +kernel) (by decide +kernel)]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey]
  linear_combination z 1 * z 7 * hp

theorem original2 (z : ℕ → K) : row z 2 = low z 2+z 4*z 5-z 1*z 8 := by
  rw [isolate z 2 [(34603008,1),(1099511627808,30)] (by decide +kernel) (by decide +kernel)]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey]
  linear_combination z 1 * z 8 * hp

theorem original4 (z : ℕ → K) :
    row z 4=C z (z 7) (z 8)-z 6*E z-9*z 1*z 9 := by
  rw [isolate z 4 [(1073741824,19),(1073741825,17),(1073741826,27),
    (1073774592,6),(1073774593,9),(1074791424,20),(34359738400,27),
    (1133871366144,2),(35184372088864,22)] (by decide +kernel) (by decide +kernel)]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey,C,A,E]
  linear_combination ((1+z 0+z 0^2+z 3+z 0*z 3+z 2*z 4)*z 6+z 1*z 7+z 1*z 9)*hp

def High (z : ℕ → K) :=
  row z 0=0 ∧ row z 1=0 ∧ row z 2=0 ∧ row z 3=0 ∧ row z 4=0

theorem high_iff (z : ℕ → K) :
    High z ↔ E z=0 ∧ z 1*z 7=low z 1+z 2*z 5 ∧ z 1*z 8=low z 2+z 4*z 5 ∧
      D z*z 5= -B z ∧ 9*z 1*z 9=C z (z 7) (z 8) := by
  rw [High,original0,original1,original2,original3,original4]
  unfold B
  constructor
  · rintro ⟨h,a,b,c,d⟩
    refine ⟨h,(sub_eq_zero.mp a).symm,(sub_eq_zero.mp b).symm,?_,?_⟩
    · linear_combination c+5*a+5*b
    · linear_combination -d-z 6*h
  · rintro ⟨h,a,b,c,d⟩
    refine ⟨h,sub_eq_zero.mpr a.symm,sub_eq_zero.mpr b.symm,?_,?_⟩
    · linear_combination c+5*a+5*b
    · linear_combination -d-z 6*h

def U (z : ℕ → K) := -B z / D z
def S (z : ℕ → K) (u : K) := (low z 1+z 2*u)/z 1
def R (z : ℕ → K) (u : K) := (low z 2+z 4*u)/z 1
def J (z : ℕ → K) (u : K) := C z (S z u) (R z u) / (9*z 1)

theorem pivot_iff (z : ℕ → K) (hx : z 1≠0) :
    High z ↔ E z=0 ∧ D z*z 5= -B z ∧ z 7=S z (z 5) ∧ z 8=R z (z 5) ∧
      z 9=J z (z 5) := by
  have h9 : (9:K) ≠ 0 := by
    intro h
    have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
    exact one_ne_zero (by linear_combination 7*h-2*hp : (1:K)=0)
  rw [high_iff]
  unfold J S R
  simp only [eq_div_iff hx,eq_div_iff (mul_ne_zero h9 hx)]
  constructor
  · rintro ⟨h,a,b,c,d⟩
    rw [←show z 7=(low z 1+z 2*z 5)/z 1 from (eq_div_iff hx).mpr (by rw [mul_comm];exact a),
        ←show z 8=(low z 2+z 4*z 5)/z 1 from (eq_div_iff hx).mpr (by rw [mul_comm];exact b)]
    exact ⟨h,c,by rw [mul_comm];exact a,by rw [mul_comm];exact b,by rw [mul_comm];exact d⟩
  · rintro ⟨h,c,a,b,d⟩
    rw [←(eq_div_iff hx).mpr a,←(eq_div_iff hx).mpr b] at d
    exact ⟨h,by rw [mul_comm];exact a,by rw [mul_comm];exact b,c,by rw [mul_comm];exact d⟩

theorem pivot_open (z : ℕ → K) (hx : z 1≠0) (hd : D z≠0) :
    High z ↔ E z=0 ∧ z 5=U z ∧ z 7=S z (U z) ∧ z 8=R z (U z) ∧ z 9=J z (U z) := by
  rw [pivot_iff z hx]
  constructor
  · rintro ⟨h,u,s,r,c⟩
    have hu : z 5=U z := (eq_div_iff hd).mpr (by rw [mul_comm];exact u)
    rw [hu] at s r c
    exact ⟨h,hu,s,r,c⟩
  · rintro ⟨h,u,s,r,c⟩
    rw [u]
    exact ⟨h,by rw [mul_comm];exact (eq_div_iff hd).mp (rfl : U z=U z),s,r,c⟩

theorem pivot_degenerate (z : ℕ → K) (hx : z 1≠0) (hd : D z=0) :
    High z ↔ E z=0 ∧ B z=0 ∧ z 7=S z (z 5) ∧ z 8=R z (z 5) ∧ z 9=J z (z 5) := by
  rw [pivot_iff z hx,hd,zero_mul,eq_comm (a:=0) (b:=-B z),neg_eq_zero]

theorem pivot_zero (z : ℕ → K) (hx : z 1=0) :
    High z ↔ E z=0 ∧ low z 1+z 2*z 5=0 ∧ low z 2+z 4*z 5=0 ∧
      D z*z 5= -B z ∧ low z 4+2*z 7*z 8=0 := by
  rw [high_iff]
  unfold C
  simp only [hx,mul_zero,zero_mul,add_zero,sub_zero,eq_comm (a:=(0:K))]

#print axioms high_iff
#print axioms pivot_open
#print axioms pivot_degenerate
#print axioms pivot_zero
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
