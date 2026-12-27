import FirstPoleTiedChains

/-! Compare the affine polynomial pieces with their packed integer lists.
Coordinates eleven and twelve are the two graded parameters. -/
namespace MultiplicationBudget.BReflection.Balanced.Sparse
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 56000

def encode : (n : ℕ) → (Fin n→ℕ) → ℕ
  | 0,_ => 0
  | n+1,e => e 0+64*encode n (fun i=>e i.succ)

theorem eval_encode {A : Type*} [CommRing A] (x : ℕ→A) (n j : ℕ) (e : Fin n→ℕ) (he : ∀ i,e i<64) :
    TransferBase64.evalMKey x n j (encode n e)=∏ i : Fin n,x (j+i.val)^(e i) := by
  induction n generalizing j with
  | zero => simp [TransferBase64.evalMKey]
  | succ n ih =>
    rw [encode,TransferBase64.evalMKey]
    have hm : (e 0+64*encode n (fun i=>e i.succ))%64=e 0 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0)]
    have hd : (e 0+64*encode n (fun i=>e i.succ))/64=encode n (fun i=>e i.succ) := by rw [Nat.add_mul_div_left _ _ (by decide : 0<64),Nat.div_eq_of_lt (he 0),Nat.zero_add]
    rw [hm,hd,ih (j+1) (fun i=>e i.succ) (fun i=>he i.succ),Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show j+1+i.val=j+(i.val+1) by omega]

variable {K : Type} [CommRing K]

def vec (R S : K) (v : Fin 11 → K) : ℕ → K := fun j =>
  if e : j<15 then (![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,R,S,0,0] : Fin 15 → K) ⟨j,e⟩ else 0

def exps (t : Term) : Fin 15 → ℕ := ![t.e 0,t.e 1,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,t.e 7,t.e 8,t.e 9,t.e 10,powerH t.e,powerS t.e,0,0]
def packed (t : Term) : ℕ × ℤ := (encode 15 (exps t),t.c)
def listOf (d : ℕ) (j : Fin 11) : IP := normalize ((part d j).map packed)

theorem exps_lt (j : Fin 11) (t : Term) (ht : t∈terms j) : ∀ i,exps t i<64 := by
  have h := (terms_valid j t ht).1
  rw [weight11_eq] at h
  have k : weight11 t.e≤29 := h.le.trans (by fin_cases j <;> decide)
  unfold weight11 at k
  intro i
  fin_cases i
  · change t.e 0<64; omega
  · change t.e 1<64; omega
  · change t.e 2<64; omega
  · change t.e 3<64; omega
  · change t.e 4<64; omega
  · change t.e 5<64; omega
  · change t.e 6<64; omega
  · change t.e 7<64; omega
  · change t.e 8<64; omega
  · change t.e 9<64; omega
  · change t.e 10<64; omega
  · change powerH t.e<64; simp only [powerH,oddDegree]; omega
  · change powerS t.e<64; simp only [powerS,midDegree,powerH,oddDegree]; omega
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _

theorem vec_map {F : Type} [CommRing F] (φ : K →+* F) (R S : K) (v : Fin 11 → K) :
    φ ∘ vec R S v=vec (φ R) (φ S) (φ ∘ v) := by
  funext i
  by_cases h : i<15
  · have finite (j : Fin 15) : φ (vec R S v j.val)=vec (φ R) (φ S) (φ ∘ v) j.val := by
      fin_cases j <;> first | rfl | exact map_zero φ
    exact finite ⟨i,h⟩
  simp [vec,h]

theorem representation (R S : K) (v : Fin 11 → K) (j : Fin 11) (t : Term) (ht : t∈terms j) :
    (t.c:K)*TransferBase64.evalMKey (vec R S v) 15 0 (encode 15 (exps t))=liftTerm R S v t := by
  rw [eval_encode _ _ _ _ (exps_lt j t ht)]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  change (t.c:K)*(v 0^(t.e 0)*(v 1^(t.e 1)*(v 2^(t.e 2)*(v 3^(t.e 3)*(v 4^(t.e 4)*(v 5^(t.e 5)*(v 6^(t.e 6)*(v 7^(t.e 7)*(v 8^(t.e 8)*(v 9^(t.e 9)*(v 10^(t.e 10)*(R^(powerH t.e)*(S^(powerS t.e)*((0:K)^(0)*((0:K)^(0)*(1))))))))))))))))=_
  rw [liftTerm,termEval_explicit]
  ring

theorem read_piece (R S : K) (v : Fin 11 → K) (d : ℕ) (j : Fin 11) :
    read (vec R S v) (listOf d j) = fragment R S v d j := by
  rw [listOf,read_normalize,fragment]
  have sub : ∀ t∈part d j,t∈terms j := by
    intro t h
    exact (List.mem_filter.mp h).1
  generalize part d j=l at *
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,packed,read,
      representation R S v j t (sub t List.mem_cons_self)]
    exact congrArg (liftTerm R S v t + ·) (ih (fun a h => sub a (List.mem_cons_of_mem _ h)))

#print axioms eval_encode
#print axioms vec_map
#print axioms exps_lt
#print axioms representation
#print axioms read_piece
end
end MultiplicationBudget.BReflection.Balanced.Sparse
