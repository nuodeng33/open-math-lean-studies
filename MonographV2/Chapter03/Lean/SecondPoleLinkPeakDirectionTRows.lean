import SecondPoleLinkPeakDirectionCResolve

/- Exact weight transport for t=b=1. The input x is replaced by vβ,
where v is the inverse c and β=cx. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


namespace TCorner

def weights : Fin 13→ℕ := ![0,1,1,2,3,0,0,6,3,1,0,3,6]

def rebase (n : ℕ) (m : PowerTerm) :=
  {m with c:=m.x+n}
def scale (b : ℤ) (m : PowerTerm) :=
  {m with coeff:=b*m.coeff}
def incL (m : PowerTerm) := {m with l:=m.l+1}
def incD (m : PowerTerm) := {m with d:=m.d+1}

def base (j : Fin 11) := (fixedC (powers j)).map (rebase 0)
def full (j : Fin 11) :=
  (fixedC (powers j)).map (rebase 1)++(slopeC (powers j)).map (rebase 0)

def minusX : List PowerTerm := [⟨-103680,0,0,0,1,0,0,0,0,0,0,0,0,0⟩]
def betaJ : List PowerTerm :=
  [⟨6480,0,0,0,1,0,0,0,0,0,1,0,0,0⟩,⟨-311040,0,0,1,1,0,0,0,0,0,0,0,0,0⟩,
   ⟨259200,0,1,0,1,0,0,0,0,0,0,0,0,0⟩,⟨-51840,0,0,0,2,0,0,0,0,1,0,0,0,0⟩]

def adj : List PowerTerm :=
  base 7++(base 6).map (scale 2)++(base 5).map (scale 2)++
    (base 4).map incL++(base 4).map (scale 2 ∘ incD)++betaJ

def mixed := full 10++adj.map (scale (-2))
def low (p : List PowerTerm) (w : Fin 13→ℕ) (d : ℕ) :=
  p.filter (fun m=>decide (mass w m<d))
def high (p : List PowerTerm) (w : Fin 13→ℕ) (d : ℕ) :=
  p.filter (fun m=>decide (d≤mass w m))

variable {K : Type} [CommRing K]
theorem read_append (x : Fin 13→K) (p q : List PowerTerm) :
    readPoly x (p++q)=readPoly x p+readPoly x q := by simp [readPoly]

theorem read_scale (x : Fin 13→K) (b : ℤ) (p : List PowerTerm) :
    readPoly x (p.map (scale b))=b*readPoly x p := by
  have m (a : PowerTerm) : upto x (scale b a)=b*upto x a := by
    simp only [upto,scale,Int.cast_mul]
    ring
  simp only [readPoly,List.map_map,Function.comp_def,m,List.sum_map_mul_left]

theorem read_incL (x : Fin 13→K) (p : List PowerTerm) :
    readPoly x (p.map incL)=x 1*readPoly x p := by
  have m (a : PowerTerm) : upto x (incL a)=x 1*upto x a := by
    simp only [upto,incL,pow_succ]
    ring
  simp only [readPoly,List.map_map,Function.comp_def,m,List.sum_map_mul_left]

theorem read_incD (x : Fin 13→K) (p : List PowerTerm) :
    readPoly x (p.map incD)=x 2*readPoly x p := by
  have m (a : PowerTerm) : upto x (incD a)=x 2*upto x a := by
    simp only [upto,incD,pow_succ]
    ring
  simp only [readPoly,List.map_map,Function.comp_def,m,List.sum_map_mul_left]

theorem read_partition (x : Fin 13→K) (p : List PowerTerm) (w : Fin 13→ℕ) (d : ℕ) :
    readPoly x p=readPoly x (low p w d)+readPoly x (high p w d) := by
  induction p with
  | nil => simp [high,low,readPoly]
  | cons m p ih =>
    unfold readPoly low high at ih ⊢
    rw [List.map_cons,List.sum_cons,ih]
    by_cases e : mass w m<d
    · simp [e,e.not_ge,add_assoc]
    simp [e,le_of_not_gt e,add_left_comm]

def vector (l : K) (z : Fin 11→K) (v β : K) : Fin 13→K :=
  ![1,l,z 0,β,z 2,z 3,z 4,z 5,v,z 7,z 8,z 9,z 10]

theorem rebase_eval (l : K) (z : Fin 11→K) (v β : K) (b : z 1=v*β) (c : z 6=0)
    (n : ℕ) (m : PowerTerm) (e : m.c=0) :
    upto (vector l z v β) (rebase n m)=v^n*upto (packed 1 l z) m := by
  change (1:K)^m.a*l^m.l*((m.coeff:K)*z 0^m.d*β^m.x*z 2^m.f*z 3^m.t*z 4^m.u*z 5^m.s*
    v^(m.x+n)*z 7^m.w*z 8^m.b*z 9^m.g*z 10^m.r)=
    v^n*(1^m.a*l^m.l*((m.coeff:K)*z 0^m.d*z 1^m.x*z 2^m.f*z 3^m.t*z 4^m.u*z 5^m.s*
    z 6^m.c*z 7^m.w*z 8^m.b*z 9^m.g*z 10^m.r))
  rw [b,c,e,pow_zero,mul_pow,pow_add]
  ring

theorem read_rebase (l : K) (z : Fin 11→K) (v β : K) (b : z 1=v*β) (c : z 6=0)
    (n : ℕ) (p : List PowerTerm) (h : ∀ m∈p,m.c=0) :
    readPoly (vector l z v β) (p.map (rebase n))=v^n*readPoly (packed 1 l z) p := by
  unfold readPoly
  rw [List.map_map,←List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun m hm=>rebase_eval l z v β b c n m (h m hm)

theorem read_fixed (l : K) (z : Fin 11→K) (v β : K) (b : z 1=v*β) (c : z 6=0)
    (n : ℕ) (i : Fin 11) :
    readPoly (vector l z v β) ((fixedC (powers i)).map (rebase n))=
      v^n*constantPart 1 l z i :=
  read_rebase l z v β b c n _ fun _ h=>of_decide_eq_true (List.mem_filter.mp h).2

theorem read_full (l : K) (z : Fin 11→K) (v β : K) (b : z 1=v*β) (c : z 6=0)
    (i : Fin 11) :
    readPoly (vector l z v β) (full i)=v*constantPart 1 l z i+coefficient 1 l z i := by
  have h (m : PowerTerm) (hm : m∈slopeC (powers i)) : m.c=0 := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    rfl
  rw [full,read_append,read_fixed l z v β b c,
    read_rebase l z v β b c 0 _ h,pow_one,pow_zero,one_mul]
  rfl

#print axioms weights
#print axioms rebase
#print axioms scale
#print axioms incL
#print axioms incD
#print axioms base
#print axioms full
#print axioms minusX
#print axioms betaJ
#print axioms adj
#print axioms mixed
#print axioms low
#print axioms high
#print axioms read_append
#print axioms read_scale
#print axioms read_incL
#print axioms read_incD
#print axioms read_partition
#print axioms vector
#print axioms rebase_eval
#print axioms read_rebase
#print axioms read_fixed
#print axioms read_full

end TCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

namespace TCorner

section
variable {K : Type} [CommRing K]

structure Input (l v β : K) (z : Fin 11→K) : Prop where
  b : z 8=1
  t : z 3=1
  c : z 6=0
  x : z 1=v*β
  expr : ∀ j : Fin 11,4 ≤ j.val → v*constantPart 1 l z j+coefficient 1 l z j=0
  origin : constantPart 1 l z 0=0
  first : constantPart 1 l z 4-103680*β=0
  middle : constantPart 1 l z 7+2*constantPart 1 l z 6+2*constantPart 1 l z 5+
    (l+2*z 0)*constantPart 1 l z 4+β*J l z=0

structure System (x : Fin 13→K) : Prop where
  one : x 0=1
  t : x 5=1
  b : x 10=1
  origin : readPoly x (base 0)=0
  fourth : readPoly x (base 4++minusX)=0
  mid : readPoly x adj=0
  rows : ∀ j : Fin 11,4 ≤ j.val → readPoly x (full j)=0

theorem betaJ_value (l v β : K) (z : Fin 11→K) (h : Input l v β z) :
    readPoly (vector l z v β) betaJ=β*J l z := by
  norm_num [readPoly,betaJ,upto,vector,J,h.b,h.x]
  ring

theorem Input.check {l v β : K} {z : Fin 11→K} (h : Input l v β z) :
    System (vector l z v β) := by
  let y := vector l z v β
  have f (j : Fin 11) : readPoly y (base j)=constantPart 1 l z j := by
    rw [base,read_fixed l z v β h.x h.c,pow_zero,one_mul]
  refine ⟨rfl,h.t,h.b,(f 0).trans h.origin,?_,?_,?_⟩
  · change readPoly y (base 4++minusX)=0
    have m : readPoly y minusX= -103680*β := by norm_num [y,vector,minusX,readPoly,upto]
    rw [read_append,f,m]
    linear_combination h.first
  · change readPoly y adj=0
    have j : readPoly y betaJ=β*J l z := betaJ_value l v β z h
    rw [adj,←List.map_map]
    simp only [read_append,read_scale,read_incD,read_incL,f,j,Int.cast_ofNat]
    change constantPart 1 l z 7+2*constantPart 1 l z 6+2*constantPart 1 l z 5+
      l*constantPart 1 l z 4+2*(z 0*constantPart 1 l z 4)+β*J l z=0
    linear_combination h.middle
  intro i hi
  rw [read_full l z v β h.x h.c]
  exact h.expr i hi

theorem System.high10 {x : Fin 13→K} (h : System x) :
    readPoly x (high mixed weights 3)=0 := by
  have a : readPoly x mixed=0 := by
    rw [mixed,read_append,read_scale,h.mid,h.rows 10 (by decide),mul_zero,zero_add]
  have q : low mixed weights 3=[⟨-12960,3,0,0,0,0,1,0,0,0,1,0,0,0⟩,
    ⟨-518400,3,1,0,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨622080,1,0,1,0,0,1,0,0,0,0,1,0,0⟩,
    ⟨12960,3,0,0,0,0,2,0,0,0,1,0,0,0⟩,
    ⟨518400,3,1,0,0,0,2,0,0,0,0,1,0,0⟩,
    ⟨-622080,1,0,1,0,0,2,0,0,0,0,1,0,0⟩] := by decide +kernel
  have zero : readPoly x (low mixed weights 3)=0 := by
    rw [q]
    norm_num [readPoly,upto,h.one,h.t,h.b]
    ring
  rw [read_partition x mixed weights 3,zero,zero_add] at a
  exact a

#print axioms betaJ_value
#print axioms Input.check
#print axioms System.high10
end
end TCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
