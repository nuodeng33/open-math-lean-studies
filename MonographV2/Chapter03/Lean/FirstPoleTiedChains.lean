import FirstPoleTiedOffset

/-! Sparse integer identities. Every term of a product is formed only
after bounding both sets of exponents. Balanced merging limits the
number of times a coefficient is copied into a longer sparse list. -/
namespace MultiplicationBudget.BReflection.Balanced.Sparse

set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

abbrev IP := List (ℕ × ℤ)

def safe : IP → Bool
  | [] => true
  | (k,_)::p => TransferBase64.mkeyExpsLe 15 31 k && safe p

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

variable {K : Type} [CommRing K] (x : ℕ → K)

def read : IP → K
  | [] => 0
  | (m,c)::p => (c:K)*TransferBase64.evalMKey x 15 0 m + read p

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

theorem read_shift {m : ℕ} (hm : TransferBase64.mkeyExpsLe 15 31 m=true) (c : ℤ) :
    ∀ p, safe p=true → read x (shift m c p)=(c:K)*TransferBase64.evalMKey x 15 0 m*read x p
  | [],_ => by simp [shift,read]
  | (k,d)::p,h => by
    rw [safe,Bool.and_eq_true] at h
    rw [shift,read,read_shift hm c p h.2,read,Int.cast_mul,
      TransferBase64.evalMKey_add_of_le _ (by decide : 31+31≤63) _ _ _ _ hm h.1]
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

def normalize (p : IP) := collect 14 (p.map fun a => [a])

def op (p q : IP) := collect 14 (products p q)
def onePair (m : ℕ) (n : ℤ) : IP := [(m,n)]

theorem read_normalize (p : IP) : read x (normalize p)=read x p := by
  rw [normalize,read_collect]
  have h : (p.map fun a => [a]).flatten=p := by
    induction p with
    | nil => rfl
    | cons a p ih => rw [List.map_cons,List.flatten_cons,ih];rfl
  rw [h]

theorem read_op (p q : IP) (hp : safe p=true) (hq : safe q=true) :
    read x (op p q) = read x p*read x q := by
  rw [op,read_collect,read_products x p q hp hq]

theorem read_plus (p q : IP) :
    read x (plus p q)=read x p+read x q := read_aux x _ _ _

def check (ps : List (IP × IP)) : Bool :=
  ps.all (fun b => safe b.1 && safe b.2) && (collect 16 (blocks ps)).isEmpty

def value : List (IP × IP) → K
  | [] => 0
  | (p,q)::ps => read x p*read x q+value ps

theorem read_blocks : ∀ t : List (IP × IP), t.all (fun b : IP × IP => safe b.1 && safe b.2)=true →
    read x (blocks t).flatten=value x t
  | [],_ => rfl
  | (p,q)::t,h => by
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [blocks,List.flatten_append,read_append,read_products x _ _ h.1.1 h.1.2,
      read_blocks t h.2,value]

theorem check_sound (ps : List (IP × IP)) (h : check ps=true) : value x ps=0 := by
  rw [check,Bool.and_eq_true,List.isEmpty_iff] at h
  rw [←read_blocks x ps h.1,←read_collect x 16,h.2,read]

theorem read_map {F : Type} [CommRing F] (φ : K →+* F) :
    ∀ q, φ (read x q)=read (φ ∘ x) q := by
  have key : ∀ n i k, φ (TransferBase64.evalMKey x n i k) =
      TransferBase64.evalMKey (φ ∘ x) n i k := by
    intro n
    induction n with
    | zero => intro i k; exact map_one φ
    | succ n ih =>
      intro i k
      rw [TransferBase64.evalMKey,map_mul,map_pow,ih,TransferBase64.evalMKey]
      rfl
  intro q
  induction q with
  | nil => exact map_zero φ
  | cons a q ih =>
    obtain ⟨m,c⟩ := a
    rw [read,map_add,map_mul,map_intCast,key,ih,read]

#print axioms read_aux
#print axioms read_products
#print axioms read_collect
#print axioms read_normalize
#print axioms read_op
#print axioms read_plus
#print axioms check_sound
#print axioms read_map
end MultiplicationBudget.BReflection.Balanced.Sparse
