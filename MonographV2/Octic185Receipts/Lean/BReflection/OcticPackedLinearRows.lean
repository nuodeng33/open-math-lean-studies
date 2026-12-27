import BReflection.H00PackedModZero
open Polynomial
namespace MultiplicationBudget.BReflection.Kronecker
noncomputable section

/-- The exact packed quotient checker proves every coefficient zero;
this is stronger than just evaluation on a fixed radix monomial map. -/
theorem productList_modZero_coeff {R:Type*} [CommRing R] {p B m D k M:ℕ}
    (hp0:(p:R)=0) {L:List ProductTree}
    (h:checkProductListModZero B p m D k M L=true):
    ∀ n:ℕ,((productListUni L).coeff n:R)=0:=by
  let q:=productListKron B L / p
  have hc:0<p ∧ 0<D ∧ productListValid m D L=true ∧
      productListOne L+1≤B ∧ p*(2^k*M)+1≤B ∧
      productListKron B L=p*q ∧ packedDigitsBound B M k q=true:=by
    simpa [checkProductListModZero,q,Bool.and_eq_true,and_assoc,decide_eq_true_eq,Nat.ble_eq,Nat.beq_eq] using h
  rcases hc with ⟨_,_,hL,hL1,hQ1,heq,hq⟩
  let P:=productListUni L
  let T:=packedDigitsPoly B k q
  have hP1:P.eval 1<B:=by
    dsimp [P];rw [←productListOne_eq];omega
  have hT1:T.eval 1≤2^k*M:=packedDigitsPoly_mass B M k q hq
  have hQmass:(C p*T).eval 1<B:=by
    rw [Polynomial.eval_mul,Polynomial.eval_C]
    exact (Nat.mul_le_mul_left p hT1).trans_lt (Nat.lt_of_succ_le hQ1)
  have hpeq:P.eval B=(C p*T).eval B:=by
    dsimp [P,T]
    rw [←productListKron_eq B m D L hL,Polynomial.eval_mul,Polynomial.eval_C,packedDigitsPoly_eval]
    exact heq
  have hpoly:P=C p*T:=poly_nat_eq_of_eval_eq hP1 hQmass hpeq
  have hp:∀ n:ℕ,(P.coeff n:R)=0:=by
    intro n
    rw [hpoly,Polynomial.coeff_C_mul,Nat.cast_mul,hp0,zero_mul]
  exact hp


/-- Arbitrary index interpretation, e.g. the 2310 degree-five module
monomials of the actual octic rank chart. -/
def indexEval {R:Type*} [CommSemiring R] (v:ℕ→R) (P:Polynomial ℕ):R :=
  P.sum fun n c => (c:R)*v n

lemma indexEval_add {R:Type*} [CommSemiring R] (v:ℕ→R)
    (P Q:Polynomial ℕ) :
    indexEval v (P+Q)=indexEval v P+indexEval v Q := by
  unfold indexEval
  refine Polynomial.sum_add_index P Q _ (fun _ => by simp) (fun _ _ _ => ?_)
  push_cast
  ring

lemma indexEval_monomial {R:Type*} [CommSemiring R] (v:ℕ→R) (n c:ℕ) :
    indexEval v (Polynomial.monomial n c)=(c:R)*v n := by
  unfold indexEval
  rw [Polynomial.sum_monomial_index]
  simp

lemma indexEval_zero {R:Type*} [CommSemiring R] (v:ℕ→R) :
    indexEval v 0=0 := by simp [indexEval]

lemma indexEval_C_mul_flat {R:Type*} [CommSemiring R] (v:ℕ→R) (c:ℕ)
    (L:List (ℕ×ℕ)) :
    indexEval v (Polynomial.C c*toUniFlat L)=(c:R)*indexEval v (toUniFlat L) := by
  induction L with
  | nil => simp [toUniFlat,indexEval_zero]
  | cons hd L ih =>
    rcases hd with ⟨n,b⟩
    simp only [toUniFlat,mul_add,indexEval_add,Polynomial.C_mul_monomial,
      indexEval_monomial,Nat.cast_mul,mul_assoc,ih]

lemma indexEval_C_mul_tree {R:Type*} [CommSemiring R] (v:ℕ→R) (c:ℕ)
    (T:BlockTree) :
    indexEval v (Polynomial.C c*toUniTree T)=(c:R)*indexEval v (toUniTree T) := by
  induction T with
  | leaf k L => exact indexEval_C_mul_flat v c (shiftList k L)
  | node l r ihl ihr =>
    simp only [toUniTree,mul_add,indexEval_add,ihl,ihr]

def scalarTreeProducts (D:ℕ) : List (ℕ×BlockTree)→List ProductTree
  | []=>[]
  | (c,T)::rest=>⟨.leaf 0 [(0,c)],T,[0],[D-1]⟩::scalarTreeProducts D rest

def weightedTreeEval {R:Type*} [CommSemiring R] (v:ℕ→R):
    List (ℕ×BlockTree)→R
  | []=>0
  | (c,T)::rest=>(c:R)*indexEval v (toUniTree T)+weightedTreeEval v rest

lemma weightedTreeEval_eq {R:Type*} [CommSemiring R] (v:ℕ→R) (D:ℕ)
    (L:List (ℕ×BlockTree)):
    indexEval v (productListUni (scalarTreeProducts D L))=weightedTreeEval v L := by
  induction L with
  | nil => simp [scalarTreeProducts,productListUni,weightedTreeEval,indexEval_zero]
  | cons hd L ih =>
    rcases hd with ⟨c,T⟩
    simp only [scalarTreeProducts,productListUni,weightedTreeEval,toUniTree,shiftList,
      toUniFlat,Polynomial.monomial_zero_left,add_zero,indexEval_add]
    -- The simplifier above also unfolds the right tree only if it is a
    -- constructor; T is a variable, so its exact identity is retained.
    rw [indexEval_C_mul_tree,ih]

/-- Exact certificate for a linear combination of indexed rows.
All index values are arbitrary: no ring homomorphism or radix-evaluation
assumption is inserted. -/
theorem weightedTree_modZero {R:Type*} [CommRing R] {p B D k M:ℕ}
    (hp0:(p:R)=0) (v:ℕ→R) {L:List (ℕ×BlockTree)}
    (h:checkProductListModZero B p 1 D k M (scalarTreeProducts D L)=true):
    weightedTreeEval v L=0 := by
  have hp : ∀ n:ℕ,((productListUni (scalarTreeProducts D L)).coeff n:R)=0 :=
    productList_modZero_coeff hp0 h
  rw [←weightedTreeEval_eq v D]
  rw [indexEval,Polynomial.sum_def]
  simp [hp]

/-- Two-index pilot with a completely arbitrary interpretation. -/
def linearRowPilot : List (ℕ×BlockTree) :=
  [(2,.leaf 0 [(0,3),(1,5)]),
   (3,.leaf 0 [(0,7),(1,2)]),
   (30,.leaf 0 [(0,27),(1,16)])]

theorem linearRowPilot_check :
    checkProductListModZero (2^16) 31 1 2 1 43 (scalarTreeProducts 2 linearRowPilot)=true := by
  decide +kernel

theorem linearRowPilot_sound {R:Type*} [CommRing R] [CharP R 31] (v:ℕ→R) :
    weightedTreeEval v linearRowPilot=0 :=
  weightedTree_modZero (CharP.cast_eq_zero R 31) v linearRowPilot_check

#print axioms linearRowPilot_check
#print axioms linearRowPilot_sound
#print axioms productList_modZero_coeff
#print axioms weightedTree_modZero
end
end MultiplicationBudget.BReflection.Kronecker
