import FirstPoleTiedChains

/-! Setting a coordinate equal to zero or one is done separately from
the matrix identities. Erasing a nonzero exponent at a zero coordinate
removes the coefficient as well. -/
namespace MultiplicationBudget.BReflection.Balanced.Sparse
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

structure Fix where
  zeros : List ℕ
  ones : List ℕ

def Fix.valid {K : Type} [CommRing K] (f : Fix) (x : ℕ → K) :=
  (∀ i∈f.zeros,x i=0) ∧ (∀ i∈f.ones,x i=1)

def Fix.shrink (f : Fix) : ℕ → ℕ → ℕ → ℕ × ℤ
  | 0,_,_ => (0,1)
  | n+1,i,k =>
    let a := f.shrink n (i+1) (k/64)
    if i∈f.zeros then (64*a.1, if k%64=0 then a.2 else 0)
    else if i∈f.ones then (64*a.1,a.2) else (k%64+64*a.1,a.2)

def Fix.prune (f : Fix) : IP → IP
  | [] => []
  | (k,c)::l =>
    let pair := f.shrink 15 0 k
    if pair.2=0 then f.prune l else (pair.1,c*pair.2)::f.prune l

def Fix.result (f : Fix) (p : IP) : IP := normalize (f.prune p)

variable {K : Type} [CommRing K] {x : ℕ → K} {f : Fix}

theorem Fix.shrink_value (h : f.valid x) : ∀ n i k,
    (((f.shrink n i k).2:ℤ):K)*TransferBase64.evalMKey x n i (f.shrink n i k).1=
      TransferBase64.evalMKey x n i k
  | 0,_,_ => by simp [shrink,TransferBase64.evalMKey]
  | n+1,i,k => by
    have ih := shrink_value h n (i+1) (k/64)
    let a := f.shrink n (i+1) (k/64)
    change ((a.2:ℤ):K)*TransferBase64.evalMKey x n (i+1) a.1=_ at ih
    have clear : TransferBase64.evalMKey x (n+1) i (64*a.1)=
        TransferBase64.evalMKey x n (i+1) a.1 := by
      rw [TransferBase64.evalMKey,Nat.mul_mod_right,pow_zero,one_mul,
        Nat.mul_div_cancel_left _ (by decide : 0<64)]
    have recKey (v : ℕ) : TransferBase64.evalMKey x (n+1) i v=
        (x i)^(v%64)*TransferBase64.evalMKey x n (i+1) (v/64) := rfl
    rw [shrink]
    by_cases hz : i∈f.zeros
    · simp only [hz,ite_true]
      rw [clear]
      by_cases he : k%64=0
      · rw [ite_eq_left he,ih,recKey k,he,pow_zero,one_mul]
      rw [ite_eq_right he,Int.cast_zero,zero_mul,recKey k,h.1 i hz,
        zero_pow he,zero_mul]
    simp only [hz,ite_false]
    by_cases ho : i∈f.ones
    · simp only [ho,ite_true]
      rw [clear,ih,recKey k,h.2 i ho,one_pow,one_mul]
    simp only [ho,ite_false]
    change ((a.2:ℤ):K)*TransferBase64.evalMKey x (n+1) i (k%64+64*a.1)=_
    rw [TransferBase64.evalMKey,recKey k,Nat.add_mul_mod_self_left,
      Nat.mod_mod,Nat.add_mul_div_left _ _ (by decide : 0<64),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0<64)),Nat.zero_add,mul_left_comm,ih]

theorem Fix.prune_value (h : f.valid x) : ∀ p, read x (f.prune p)=read x p
  | [] => rfl
  | (k,c)::p => by
    have hn := shrink_value h 15 0 k
    rw [prune]
    dsimp only
    split
    · rename_i he
      rw [he,Int.cast_zero,zero_mul] at hn
      rw [prune_value h p,read,←hn,mul_zero,zero_add]
    rw [read,prune_value h p,read,Int.cast_mul,mul_assoc,hn]

theorem Fix.result_value (h : f.valid x) (p : IP) :
    read x (f.result p)=read x p := by rw [result,read_normalize,prune_value h p]

theorem Fix.prove (h : f.valid x) {p q : IP} (e : f.result p=q) :
    read x p=read x q := by rw [←result_value h p,e]

#print axioms Fix.shrink_value
#print axioms Fix.prune_value
#print axioms Fix.result_value
#print axioms Fix.prove
end MultiplicationBudget.BReflection.Balanced.Sparse
