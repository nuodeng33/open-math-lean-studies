import ShiftLabel.Rows
import SecondFinitePivotCertificate
import Mathlib.Tactic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

/-- A variable on the bounded shift chart is either a constant,
a standard coordinate, or multiplied by the scale in slot eight. -/
structure DispKey where
  c : ℚ
  l : ℕ
  key : ℕ

def dispVariable (i : ℕ) : DispKey :=
  if i=1 then ⟨-1,0,0⟩
  else if i=11 then ⟨24,0,0⟩
  else if i=3 ∨ i=4 ∨ i=6 ∨ i=8 ∨ i=9 ∨ i=20 then ⟨0,0,0⟩
  else if i=10 ∨ i=12 ∨ i=15 ∨ i=16 ∨ i=18 ∨ (22≤ i ∧ 2≤ i%4)
    then ⟨1,1,1⟩
    else ⟨1,0,1⟩

def dispSubstitute (x : ℕ→E) (i : ℕ) :=
  let y := dispVariable i
  algebraMap ℚ E y.c*x 8^y.l*x i^y.key

def dispCode : ℕ→ℕ→ℕ→DispKey
  | 0,_,_ => ⟨1,0,0⟩
  | n+1,i,k =>
    let q := dispVariable i
    let d := k%64
    let t := dispCode n (i+1) (k/64)
    ⟨q.c^d*t.c,q.l*d+t.l,q.key*d+64*t.key⟩

theorem disp_key (x : ℕ→E) : ∀ n i m,
    let t := dispCode n i m
    evalMKey (dispSubstitute x) n i m=algebraMap ℚ E t.c*x 8^t.l*evalMKey x n i t.key
  | 0,_,_ => by simp [dispCode,evalMKey]
  | n+1,i,m => by
    let q := dispVariable i
    let t := dispCode n (i+1) (m/64)
    let k := q.key*(m%64)
    have hk : k<64 := by
      have hq : q.key≤1 := by
        unfold q dispVariable
        split_ifs <;> decide
      exact (Nat.mul_le_mul_right (m%64) hq).trans_lt (by rw [one_mul];exact Nat.mod_lt _ (by decide))
    have ha : (k+64*t.key)%64=k := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
    have hb : (k+64*t.key)/64=t.key := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0<64),Nat.div_eq_of_lt hk,zero_add]
    change (algebraMap ℚ E q.c*x 8^q.l*x i^q.key)^(m%64)*
        evalMKey (dispSubstitute x) n (i+1) (m/64)=
      algebraMap ℚ E (q.c^(m%64)*t.c)*x 8^(q.l*(m%64)+t.l)*
        (x i^((k+64*t.key)%64)*evalMKey x n (i+1) ((k+64*t.key)/64))
    rw [ha,hb,disp_key x n (i+1) (m/64)]
    unfold k t
    rw [map_mul,map_pow,pow_add,pow_mul,pow_mul,mul_pow,mul_pow]
    ring

omit [CharZero E] in
theorem disp_put (x : ℕ→E) (d : ℕ) (hd : d<64) :
    ∀ n i j m, j<n→digit64 m j=0 →
      evalMKey x n i (m+d*64^j)=evalMKey x n i m*x (i+j)^d
  | 0,_,_,_,h,_ => by omega
  | n+1,i,0,m,_,hm => by
    change m%64=0 at hm
    have h : m+d=d+64*(m/64) := by omega
    have h₁ : (m+d)%64=d := by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    have h₂ : (m+d)/64=m/64 := by
      rw [h,Nat.add_mul_div_left _ _ (by decide : 0<64),Nat.div_eq_of_lt hd,zero_add]
    rw [pow_zero,mul_one,evalMKey,evalMKey,h₁,h₂,hm,pow_zero,one_mul,Nat.add_zero,mul_comm]
    simp only [Nat.add_zero]
  | n+1,i,j+1,m,hj,hm => by
    rw [pow_succ',←Nat.mul_assoc d 64,Nat.mul_comm d 64,Nat.mul_assoc,
      evalMKey,evalMKey,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<64),
      disp_put x d hd n (i+1) j (m/64) (by omega) hm,
      show i+1+j=i+(j+1) by omega,mul_assoc]

def dispKeyValid (z : DispKey) :=
  decide (z.l<64 ∧ digit64 z.key 8=0)

theorem disp_key_at (x : ℕ→E) (m : ℕ) (h : dispKeyValid (dispCode 41 0 m)=true) :
    let z := dispCode 41 0 m
    evalMKey (dispSubstitute x) 41 0 m=algebraMap ℚ E z.c*evalMKey x 41 0 (z.key+z.l*64^8) := by
  let z := dispCode 41 0 m
  obtain ⟨hl,hk⟩ : z.l<64 ∧ digit64 z.key 8=0 := of_decide_eq_true h
  have hj := disp_put x z.l hl 41 0 8 z.key (by decide) hk
  change _=algebraMap ℚ E z.c*evalMKey x 41 0 (z.key+z.l*64^8)
  rw [disp_key,hj]
  change algebraMap ℚ E z.c*x 8^z.l*evalMKey x 41 0 z.key=
    algebraMap ℚ E z.c*(evalMKey x 41 0 z.key*x 8^z.l)
  rw [mul_assoc,mul_comm (x 8^z.l)]

def dispQuick : ℕ→ℕ→ℕ→DispKey
  | 0,_,_ => ⟨1,0,0⟩
  | n+1,i,k =>
    let q := dispVariable i
    let d := k%64
    let t := dispQuick n (i+1) (k/64)
    if d=0 then ⟨t.c,t.l,64*t.key⟩ else
      ⟨q.c^d*t.c,q.l*d+t.l,q.key*d+64*t.key⟩

theorem disp_quick : ∀ n i k, dispQuick n i k=dispCode n i k
  | 0,_,_ => rfl
  | n+1,i,k => by
    simp only [dispQuick,dispCode,disp_quick n (i+1) (k/64)]
    by_cases h : k%64=0 <;> simp [h]

#print axioms disp_put
#print axioms dispQuick
#print axioms disp_quick

def dispBody : RP→RP
  | [] => []
  | (m,a)::p =>
    let z := dispQuick 41 0 m
    if a*z.c=0 then dispBody p else (z.key+z.l*64^8,a*z.c)::dispBody p

def dispValid : RP→Bool
  | [] => true
  | (m,_)::p => dispKeyValid (dispQuick 41 0 m) && dispValid p

theorem disp_body (x : ℕ→E) : ∀ p : RP, dispValid p=true →
    evalR 41 (dispSubstitute x) p=evalR 41 x (dispBody p)
  | [],_ => rfl
  | (m,a)::p,h => by
    simp only [dispValid,Bool.and_eq_true,disp_quick] at h
    rw [evalR,disp_body x p h.2,disp_key_at x m h.1,←mul_assoc,←map_mul]
    simp only [dispBody,disp_quick]
    split
    · rename_i he
      rw [he,map_zero,zero_mul,zero_add]
    · rfl

def dispMerge : ℕ→RP→RP
  | 0,p => p
  | n+1,p => if p.length≤1 then p else
    mergeRat (dispMerge n (p.take (p.length/2))) (dispMerge n (p.drop (p.length/2)))

theorem disp_merge (x : ℕ→E) : ∀ n (p : RP), evalR 41 x (dispMerge n p)=evalR 41 x p
  | 0,_ => rfl
  | n+1,p => by
    rw [dispMerge]
    split
    · rfl
    · rw [evalR_merge,disp_merge x n,disp_merge x n,←evalR_append,List.take_append_drop]

def dispFold (p : RP) := dispMerge 11 (dispBody p)

theorem disp_fold (x : ℕ→E) (p : RP) (h : dispValid p=true) :
    evalR 41 (dispSubstitute x) p=evalR 41 x (dispFold p) := by
  rw [dispFold,disp_merge,disp_body x p h]

theorem disp_fold_apply (x : ℕ→E) (p q : RP) (h : dispValid p=true)
    (he : dispFold p=q) : evalR 41 (dispSubstitute x) p=evalR 41 x q :=
  (disp_fold x p h).trans (congrArg (evalR 41 x) he)

#print axioms disp_fold_apply
#print axioms DispKey
#print axioms dispVariable
#print axioms dispSubstitute
#print axioms dispCode
#print axioms disp_key
#print axioms dispKeyValid
#print axioms disp_key_at
#print axioms dispBody
#print axioms dispValid
#print axioms disp_body
#print axioms dispMerge
#print axioms disp_merge
#print axioms dispFold
#print axioms disp_fold
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
