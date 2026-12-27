import SixthRatJetSound

/-! Sparse integer identities. Every term of a product is formed only
after bounding both sets of exponents. Balanced merging limits the
number of times a coefficient is copied into a longer sparse list. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 1450000
set_option maxRecDepth 31000

abbrev IP := List (ℕ × ℤ)

def safe : IP → Bool
  | [] => true
  | (k,_)::p => mkeyExpsLe 43 31 k && safe p

def addAux : ℕ → IP → IP → IP
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(k,c)::p,(j,d)::q =>
    if Nat.blt k j then (k,c)::addAux n p ((j,d)::q)
    else if Nat.blt j k then (j,d)::addAux n ((k,c)::p) q
    else if c+d=0 then addAux n p q else (k,c+d)::addAux n p q

def plus (p q : IP) := addAux (p.length+q.length) p q

def shift (k : ℕ) (c : ℤ) : IP → IP
  | [] => []
  | (j,d)::p => (k+j,c*d)::shift k c p

def gather : List IP → List IP
  | [] => []
  | [p] => [p]
  | p::q::t => plus p q::gather t

def collect : ℕ → List IP → IP
  | 0,t => t.flatten
  | n+1,t => collect n (gather t)

def products : IP → IP → List IP
  | [],_ => []
  | (k,c)::p,q => shift k c q::products p q

def blocks : List (IP × IP) → List IP
  | [] => []
  | (p,q)::t => products p q ++ blocks t

def rat : IP → RP
  | [] => []
  | (k,c)::p => (k,(c:ℚ))::rat p

variable {K : Type} [Field K] (x : ℕ → K)

def read : IP → K
  | [] => 0
  | (m,c)::p => (c:K)*evalMKey x 43 0 m + read p

theorem read_rat [Algebra ℚ K] : ∀ p : IP, evalR 43 x (rat p)=read x p
  | [] => rfl
  | (m,c)::p => by rw [rat,read,evalR,read_rat p,map_intCast]

theorem read_append : ∀ p q : IP, read x (p++q)=read x p+read x q
  | [],q => by simp [read]
  | (m,c)::p,q => by rw [List.cons_append,read,read,read_append p q,add_assoc]

theorem read_aux : ∀ (n : ℕ) (p q : IP),
    read x (addAux n p q)=read x p+read x q
  | 0,p,q => read_append x p q
  | _+1,[],q => by simp [addAux,read]
  | _+1,(m,c)::p,[] => by simp [addAux,read]
  | n+1,(m,c)::p,(k,d)::q => by
    rw [addAux]
    split
    · simp only [read,read_aux n]
      ring
    · rename_i hm
      split
      · rw [read,read_aux n]
        simp only [read]
        ring
      · rename_i hk
        rw [Nat.blt_eq] at hm hk
        have e : m=k := by omega
        subst k
        split
        · rename_i hz
          rw [read_aux n,read,read]
          have he : (c:K)+(d:K)=0 := by rw [←Int.cast_add,hz,Int.cast_zero]
          rw [show (c:K) = -(d:K) from eq_neg_of_add_eq_zero_left he]
          ring
        · simp only [read,read_aux n,Int.cast_add]
          ring

theorem read_shift {m : ℕ} (hm : mkeyExpsLe 43 31 m=true) (c : ℤ) :
    ∀ p, safe p=true → read x (shift m c p)=(c:K)*evalMKey x 43 0 m*read x p
  | [],_ => by simp [shift,read]
  | (k,d)::p,h => by
    rw [safe,Bool.and_eq_true] at h
    rw [shift,read,read_shift hm c p h.2,read,Int.cast_mul,
      evalMKey_add_of_le _ (by decide : 31+31≤63) _ _ _ _ hm h.1]
    ring

theorem read_gather : ∀ t : List IP, read x (gather t).flatten=read x t.flatten
  | [] => rfl
  | [_] => rfl
  | p::q::t => by
    rw [gather,List.flatten_cons,read_append,plus,read_aux,read_gather t,List.flatten_cons,
      List.flatten_cons,read_append,read_append,add_assoc]

theorem read_collect : ∀ (n : ℕ) (t : List IP), read x (collect n t)=read x t.flatten
  | 0,_ => rfl
  | n+1,t => by rw [collect,read_collect n,read_gather]

theorem read_products : ∀ p q, safe p=true → safe q=true →
    read x (products p q).flatten=read x p*read x q
  | [],_,_,_ => by simp [products,read]
  | (m,c)::p,q,a,b => by
    rw [safe,Bool.and_eq_true] at a
    rw [products,List.flatten_cons,read_append,read_shift x a.1 c _ b,read_products p q a.2 b,
      read,add_mul]

def zeroProduct (t : List (IP × IP)) : Prop :=
  ∀ b ∈ t, safe b.1=true ∧ safe b.2=true ∧ read x b.1=0

theorem read_blocks : ∀ t, zeroProduct x t → read x (blocks t).flatten=0
  | [],_ => rfl
  | (p,q)::t,h => by
    have a := h (p,q) List.mem_cons_self
    rw [blocks,List.flatten_append,read_append,read_products x _ _ a.1 a.2.1,
      read_blocks t (fun b e => h b (List.mem_cons_of_mem _ e))]
    change read x p*read x q+0=0
    rw [show read x p=0 from a.2.2,zero_mul,add_zero]

theorem vanishing [Algebra ℚ K] {p : RP} {q : IP} (e : scaleRat 81 p=rat q) (h : evalR 43 x p=0) :
    read x q=0 := by rw [←read_rat,←e,evalR_scale,h,mul_zero]

theorem ideal {t : List (IP × IP)} (e : zeroProduct x t) {m : ℕ} {c : ℤ}
    (h : collect 8 (blocks t)=[(m,c)]) : (c:K)*evalMKey x 43 0 m=0 := by
  have a := read_blocks x t e
  rw [←read_collect x 8,h,read,read,add_zero] at a
  exact a

#print axioms read_rat
#print axioms read_aux
#print axioms read_products
#print axioms read_collect
#print axioms vanishing
#print axioms ideal
end MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
