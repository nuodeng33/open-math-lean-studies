import BReflection.KroneckerTree
open Polynomial
namespace MultiplicationBudget.BReflection.Kronecker
noncomputable section

/-- A single product of original nonnegative coefficient trees, with
explicit digit bounds. The signed identity is represented by moving
negative terms to the opposite side; each product is checked. -/
structure ProductTree where
  left : BlockTree
  right : BlockTree
  leftBound : List ℕ
  rightBound : List ℕ

def productTreeValid (m D:ℕ) (t:ProductTree):Bool :=
  degSumLt m D t.leftBound t.rightBound &&
  sortedTree t.left && sortedTree t.right &&
  validRadixTree m D t.leftBound t.left &&
  validRadixTree m D t.rightBound t.right

def productListValid (m D:ℕ) (L:List ProductTree):Bool :=
  L.all (productTreeValid m D)

def productListOne : List ProductTree→ℕ
  | []=>0
  | a::L=>Nat.add (Nat.mul (evalOneTree a.left) (evalOneTree a.right)) (productListOne L)

def productListKron (B:ℕ) : List ProductTree→ℕ
  | []=>0
  | a::L=>Nat.add (Nat.mul (evalBlockTree B a.left) (evalBlockTree B a.right)) (productListKron B L)

def productListUni : List ProductTree→Polynomial ℕ
  | []=>0
  | a::L=>toUniTree a.left * toUniTree a.right + productListUni L

def productListRadix {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R) : List ProductTree→R
  | []=>0
  | a::L=>evalRadixTree m D x a.left * evalRadixTree m D x a.right+
    productListRadix m D x L

theorem productListOne_eq (L:List ProductTree):
    productListOne L=(productListUni L).eval 1:=by
  induction L with
  | nil=>simp [productListOne,productListUni]
  | cons a L ih=>
    simp only [productListOne,productListUni,Polynomial.eval_add,Polynomial.eval_mul,
      evalOneTree_eq,ih]
    rfl

theorem productListKron_eq (B m D:ℕ) (L:List ProductTree) (h:productListValid m D L=true):
    productListKron B L=(productListUni L).eval B:=by
  induction L with
  | nil=>simp [productListKron,productListUni]
  | cons a L ih=>
    simp only [productListValid,List.all_cons,Bool.and_eq_true] at h
    have ha:=h.1
    simp only [productTreeValid,Bool.and_eq_true,and_assoc] at ha
    rcases ha with ⟨_,hl,hr,_,_⟩
    simp only [productListKron,productListUni,Polynomial.eval_add,Polynomial.eval_mul,
      evalBlockTree_eq B a.left hl,evalBlockTree_eq B a.right hr,ih h.2]
    rfl

theorem psiRadix_productList {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (hD:0<D) (L:List ProductTree) (h:productListValid m D L=true):
    psiRadix m D x (productListUni L)=productListRadix m D x L:=by
  induction L with
  | nil=>simp [productListUni,productListRadix,psiRadix]
  | cons a L ih=>
    simp only [productListValid,List.all_cons,Bool.and_eq_true] at h
    have ha:=h.1
    simp only [productTreeValid,Bool.and_eq_true,and_assoc] at ha
    rcases ha with ⟨hb,_,_,hl,hr⟩
    rw [productListUni,productListRadix,psiRadix_add,
      psiRadix_mul_toUniTree hD x (degSumLt_sound hb) a.left a.right hl hr,ih h.2]

/-- Exact multi-product identity checker. Bounds use total nonnegative
coefficient mass, not a probabilistic checksum. Radix digit bounds
ensure no cross-variable carry. The final comparison is one arithmetic
equality of large naturals, which the kernel verifies. -/
def checkProductListIdentity (B m D:ℕ) (L R:List ProductTree):Bool :=
  decide (0<D) && productListValid m D L && productListValid m D R &&
    Nat.ble (productListOne L+1) B && Nat.ble (productListOne R+1) B &&
    Nat.beq (productListKron B L) (productListKron B R)

theorem productList_identity {R:Type*} [CommSemiring R] {B m D:ℕ}
    (x:Fin m→R) {L T:List ProductTree}
    (h:checkProductListIdentity B m D L T=true):
    productListRadix m D x L=productListRadix m D x T:=by
  simp only [checkProductListIdentity,Bool.and_eq_true,and_assoc,decide_eq_true_eq,
    Nat.ble_eq,Nat.beq_eq] at h
  rcases h with ⟨hD,hL,hT,hL1,hT1,heq⟩
  rw [productListOne_eq] at hL1 hT1
  rw [productListKron_eq B m D L hL,productListKron_eq B m D T hT] at heq
  have hpoly := poly_nat_eq_of_eval_eq (Nat.lt_of_succ_le hL1) (Nat.lt_of_succ_le hT1) heq
  have hp := congrArg (psiRadix m D x) hpoly
  rw [psiRadix_productList m D x hD L hL,psiRadix_productList m D x hD T hT] at hp
  exact hp

#print axioms productList_identity
end
end MultiplicationBudget.BReflection.Kronecker
