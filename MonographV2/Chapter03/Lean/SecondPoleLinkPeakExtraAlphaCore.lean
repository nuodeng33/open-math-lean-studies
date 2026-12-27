import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 40000
variable {K : Type} [Field K]

/-- Five finite base-32 digits and one unbounded final digit. -/
structure Point (K : Type) where
  x : K
  t : K
  c : K
  r : K
  e : K
  s : K

abbrev Table := List (ℕ × ℤ)

def digit (n : ℕ) : Bool := decide (n%32<16)
def good (n : ℕ) : Bool :=
  (((digit n && digit (n/32)) && digit (n/1024)) && digit (n/32768)) && digit (n/1048576)

def valid : Table→Bool
  | [] => true
  | (i,_)::q => good i && valid q

def word (z : Point K) (i : ℕ) :=
  z.x^(i%32) * z.t^(i/32%32) * z.c^(i/1024%32) * z.r^(i/32768%32) *
    z.e^(i/1048576%32) * z.s^(i/33554432)

def value (z : Point K) : Table→K
  | [] => 0
  | (i,a)::q => (a:K)*word z i + value z q

theorem split_digit (i j : ℕ) (a : digit i=true) (b : digit j=true) :
    (i+j)%32=i%32+j%32 ∧ (i+j)/32=i/32+j/32 := by
  simp only [digit,decide_eq_true_eq] at a b
  omega

theorem word_mul (z : Point K) (i j : ℕ) (a : good i=true) (b : good j=true) :
    word z (i+j)=word z i*word z j := by
  simp only [good,Bool.and_eq_true] at a b
  obtain ⟨⟨⟨⟨u0,u1⟩,u2⟩,u3⟩,u4⟩ := a
  obtain ⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4⟩ := b
  obtain ⟨m0,d0⟩ := split_digit _ _ u0 v0
  have d1 : (i+j)/1024=i/1024+j/1024 := by
    have d := (split_digit _ _ u1 v1).2
    rw [←d0,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at d
    exact d
  have d2 : (i+j)/32768=i/32768+j/32768 := by
    have d := (split_digit _ _ u2 v2).2
    rw [←d1,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at d
    exact d
  have d3 : (i+j)/1048576=i/1048576+j/1048576 := by
    have d := (split_digit _ _ u3 v3).2
    rw [←d2,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at d
    exact d
  have d4 : (i+j)/33554432=i/33554432+j/33554432 := by
    have d := (split_digit _ _ u4 v4).2
    rw [←d3,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at d
    exact d
  unfold word
  rw [m0,d0,d1,d2,d3,d4,(split_digit _ _ u1 v1).1,(split_digit _ _ u2 v2).1,
    (split_digit _ _ u3 v3).1,(split_digit _ _ u4 v4).1]
  simp only [pow_add]
  ac_rfl

def weave (i : ℕ) (a : ℤ) (f : Table→Table) : Table→Table
  | [] => (i,a)::f []
  | (j,b)::q =>
    if i=j then
      if a+b=0 then f q else (i,a+b)::f q
    else if i<j then (i,a)::f ((j,b)::q)
    else (j,b)::weave i a f q

def merge : Table→Table→Table
  | [] => id
  | (i,a)::p => weave i a (merge p)

theorem value_weave (z : Point K) (i : ℕ) (a : ℤ) {f : Table→Table} (u : K)
    (hf : ∀ q, value z (f q)=u+value z q) (p : Table) :
    value z (weave i a f p)=a*word z i+u+value z p := by
  induction p with
  | nil => simp only [weave,value,hf];ring
  | cons k p ih =>
    obtain ⟨j,b⟩ := k
    rw [weave]
    split
    · rename_i e
      subst j
      split
      · rename_i h
        have t : (a:K)+b=0 := by
          have y := congrArg (fun x : ℤ=>(x:K)) h
          simpa only [Int.cast_add,Int.cast_zero] using y
        rw [hf,value]
        linear_combination -(word z i)*t
      rw [value,value,hf,Int.cast_add]
      ring
    split
    · rw [value,hf]
      ring
    rw [value,value,ih]
    ring

theorem value_merge (z : Point K) (p q : Table) :
    value z (merge p q)=value z p+value z q := by
  induction p generalizing q with
  | nil => simp only [merge,id_eq,value,zero_add]
  | cons k p ih =>
    obtain ⟨i,a⟩ := k
    rw [merge,value_weave z i a (value z p) ih,value]

def shift (i : ℕ) (a : ℤ) : Table→Table
  | [] => []
  | (j,b)::q => (i+j,a*b)::shift i a q

def times : Table→Table→Table
  | [],_ => []
  | (i,a)::p,q => merge (shift i a q) (times p q)

theorem value_shift (z : Point K) (i : ℕ) (a : ℤ) (p : Table)
    (ha : good i=true) (hp : valid p=true) :
    value z (shift i a p)=a*word z i*value z p := by
  induction p with
  | nil => rw [shift,value,mul_zero]
  | cons k p ih =>
    obtain ⟨j,b⟩ := k
    rw [valid,Bool.and_eq_true] at hp
    rw [shift,value,value,Int.cast_mul,word_mul _ _ _ ha hp.1,ih hp.2]
    ring

theorem value_times (z : Point K) (p q : Table) (hp : valid p=true) (hq : valid q=true) :
    value z (times p q)=value z p*value z q := by
  induction p with
  | nil => rw [times,value,zero_mul]
  | cons k p ih =>
    obtain ⟨i,a⟩ := k
    rw [valid,Bool.and_eq_true] at hp
    rw [times,value_merge,value_shift z i a q hp.1 hq,ih hp.2,value,add_mul]

theorem fold_zero (z : Point K) {p q : Table}
    (hp : value z p=0) (hq : value z q=0) : value z (merge p q)=0 := by
  rw [value_merge,hp,hq,add_zero]

theorem zero_times (z : Point K) (p q : Table) (hp : valid p=true) (hq : valid q=true)
    (eq : value z p=0) : value z (times p q)=0 := by
  rw [value_times _ _ _ hp hq,eq,zero_mul]

#print axioms Point
#print axioms Table
#print axioms digit
#print axioms good
#print axioms valid
#print axioms word
#print axioms value
#print axioms split_digit
#print axioms word_mul
#print axioms weave
#print axioms merge
#print axioms value_weave
#print axioms value_merge
#print axioms shift
#print axioms times
#print axioms value_shift
#print axioms value_times
#print axioms fold_zero
#print axioms zero_times
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
