import BReflection.OcticPackedLinearRows
open Polynomial
namespace MultiplicationBudget.BReflection.Kronecker
noncomputable section

/-- A polynomial sliced in one outer variable; every coefficient is a
Kronecker tree over the remaining variables. -/
structure OuterSlice where
  power : ℕ
  tree : BlockTree
  bound : List ℕ

structure OuterSlicePair where
  left : List OuterSlice
  right : List OuterSlice

def outerPoly {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R):
    List OuterSlice→Polynomial R
  | []=>0
  | a::L=>monomial a.power (evalRadixTree m D x a.tree)+outerPoly m D x L

def outerMonoAt (e:ℕ) (a:OuterSlice):List OuterSlice→List ProductTree
  | []=>[]
  | b::L=>
    if e=a.power+b.power then
      ⟨a.tree,b.tree,a.bound,b.bound⟩::outerMonoAt e a L
    else outerMonoAt e a L

def outerPairAt (e:ℕ) (B:List OuterSlice):List OuterSlice→List ProductTree
  | []=>[]
  | a::A=>outerMonoAt e a B++outerPairAt e B A

def outerProductsAt (e:ℕ):List OuterSlicePair→List ProductTree
  | []=>[]
  | p::L=>outerPairAt e p.right p.left++outerProductsAt e L

def outerProductsPoly {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R):
    List OuterSlicePair→Polynomial R
  | []=>0
  | p::L=>outerPoly m D x p.left * outerPoly m D x p.right + outerProductsPoly m D x L

lemma productListRadix_append {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (A B:List ProductTree):
    productListRadix m D x (A++B)=productListRadix m D x A+productListRadix m D x B:=by
  induction A with
  | nil=>simp [productListRadix]
  | cons a A ih=>simp only [List.cons_append,productListRadix,ih,add_assoc]

lemma coeff_outerMono {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (e:ℕ) (a:OuterSlice) (B:List OuterSlice):
    ((monomial a.power (evalRadixTree m D x a.tree))*outerPoly m D x B).coeff e=
      productListRadix m D x (outerMonoAt e a B):=by
  induction B with
  | nil=>simp [outerPoly,outerMonoAt,productListRadix]
  | cons b B ih=>
    simp only [outerPoly,mul_add,coeff_add,monomial_mul_monomial,ih]
    by_cases he:e=a.power+b.power
    · simp only [outerMonoAt,he,ite_true,coeff_monomial_apply,productListRadix]
    · simp only [outerMonoAt,he,ite_false,coeff_monomial_apply,zero_add]

lemma coeff_outerPair {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (e:ℕ) (A B:List OuterSlice):
    (outerPoly m D x A*outerPoly m D x B).coeff e =
      productListRadix m D x (outerPairAt e B A):=by
  induction A with
  | nil=>simp [outerPoly,outerPairAt,productListRadix]
  | cons a A ih=>
    simp only [outerPoly,add_mul,coeff_add,coeff_outerMono,ih,outerPairAt,
      productListRadix_append]

lemma coeff_outerProducts {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (e:ℕ) (L:List OuterSlicePair):
    (outerProductsPoly m D x L).coeff e =
      productListRadix m D x (outerProductsAt e L):=by
  induction L with
  | nil=>simp [outerProductsPoly,outerProductsAt,productListRadix]
  | cons a L ih=>
    simp only [outerProductsPoly,coeff_add,coeff_outerPair,ih,outerProductsAt,
      productListRadix_append]

def outerBoundOK (d:ℕ) (L:List OuterSlicePair):Bool :=
  L.all fun p=>p.left.all fun a=>p.right.all fun b=>decide (a.power+b.power≤d)

lemma outerMono_empty (d e:ℕ) (a:OuterSlice) (B:List OuterSlice) (he:d<e)
    (h:B.all (fun b=>decide (a.power+b.power≤d))=true):
    outerMonoAt e a B=[]:=by
  induction B with
  | nil=>rfl
  | cons b B ih=>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hb:a.power+b.power≤d:=of_decide_eq_true h.1
    have hn:e≠a.power+b.power:=by omega
    simp only [outerMonoAt,hn,ite_false,ih h.2]

lemma outerPair_empty (d e:ℕ) (A B:List OuterSlice) (he:d<e)
    (h:A.all (fun a=>B.all (fun b=>decide (a.power+b.power≤d)))=true):
    outerPairAt e B A=[]:=by
  induction A with
  | nil=>rfl
  | cons a A ih=>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [outerPairAt,outerMono_empty d e a B he h.1,ih h.2,List.nil_append]

lemma outerProducts_empty (d e:ℕ) (L:List OuterSlicePair) (he:d<e)
    (h:outerBoundOK d L=true):
    outerProductsAt e L=[]:=by
  induction L with
  | nil=>rfl
  | cons p L ih=>
    simp only [outerBoundOK,List.all_cons,Bool.and_eq_true] at h
    simp only [outerProductsAt,outerPair_empty d e p.left p.right he h.1,
      ih h.2,List.nil_append]

/-- Cast-zero version valid even if the actual ideal quotient is zero. -/
theorem productList_modZero_cast {R:Type*} [CommRing R] {p B m D k M:ℕ}
    (hp0:(p:R)=0) (x:Fin m→R) {L:List ProductTree}
    (h:checkProductListModZero B p m D k M L=true):
    productListRadix m D x L=0:=by
  let q:=productListKron B L/p
  have hc:0<p ∧ 0<D ∧ productListValid m D L=true ∧
      productListOne L+1≤B ∧ p*(2^k*M)+1≤B ∧
      productListKron B L=p*q ∧ packedDigitsBound B M k q=true:=by
    simpa [checkProductListModZero,q,Bool.and_eq_true,and_assoc,decide_eq_true_eq,
      Nat.ble_eq,Nat.beq_eq] using h
  have hz:∀ n:ℕ,((productListUni L).coeff n:R)=0:=productList_modZero_coeff hp0 h
  have hv:psiRadix m D x (productListUni L)=0:=by
    rw [psiRadix,Polynomial.sum_def]
    simp [hz]
  exact (psiRadix_productList m D x hc.2.1 L hc.2.2.1).symm.trans hv

/-- Each exact checked outer coefficient suffices to prove the entire
polynomial product sum zero over the actual quotient ring. -/
theorem outerProducts_poly_zero {R:Type*} [CommRing R] {p:ℕ}
    (hp0:(p:R)=0) (m D:ℕ) (x:Fin m→R)
    (L:List OuterSlicePair) (d:ℕ)
    (B k M:Fin (d+1)→ℕ)
    (hbound:outerBoundOK d L=true)
    (hcheck:∀ j:Fin (d+1), checkProductListModZero (B j) p m D (k j) (M j)
      (outerProductsAt j.val L)=true):
    outerProductsPoly m D x L=0:=by
  ext n
  rw [coeff_outerProducts,Polynomial.coeff_zero]
  by_cases hn:n≤d
  · exact productList_modZero_cast hp0 x (hcheck ⟨n,Nat.lt_succ_of_le hn⟩)
  · rw [outerProducts_empty d n L (by omega) hbound]
    rfl

def outerValue {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R) (z:R):
    List OuterSlice→R
  | []=>0
  | a::L=>evalRadixTree m D x a.tree*z^a.power+outerValue m D x z L

def outerProductsValue {R:Type*} [CommSemiring R] (m D:ℕ)
    (x:Fin m→R) (z:R):List OuterSlicePair→R
  | []=>0
  | p::L=>outerValue m D x z p.left*outerValue m D x z p.right+outerProductsValue m D x z L

lemma outerPoly_eval {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (z:R) (L:List OuterSlice):
    (outerPoly m D x L).eval z=outerValue m D x z L:=by
  induction L with
  | nil=>simp [outerPoly,outerValue]
  | cons a L ih=>simp only [outerPoly,outerValue,Polynomial.eval_add,
      Polynomial.eval_monomial,ih]

lemma outerProducts_eval {R:Type*} [CommSemiring R] (m D:ℕ) (x:Fin m→R)
    (z:R) (L:List OuterSlicePair):
    (outerProductsPoly m D x L).eval z=outerProductsValue m D x z L:=by
  induction L with
  | nil=>simp [outerProductsPoly,outerProductsValue]
  | cons a L ih=>simp only [outerProductsPoly,outerProductsValue,Polynomial.eval_add,
      Polynomial.eval_mul,outerPoly_eval,ih]

theorem outerProducts_value_zero {R:Type*} [CommRing R] {p:ℕ}
    (hp0:(p:R)=0) (m D:ℕ) (x:Fin m→R) (z:R)
    (L:List OuterSlicePair) (d:ℕ)
    (B k M:Fin (d+1)→ℕ)
    (hbound:outerBoundOK d L=true)
    (hcheck:∀ j:Fin (d+1), checkProductListModZero (B j) p m D (k j) (M j)
      (outerProductsAt j.val L)=true):
    outerProductsValue m D x z L=0:=by
  rw [←outerProducts_eval, outerProducts_poly_zero hp0 m D x L d B k M hbound hcheck]
  exact Polynomial.eval_zero

#print axioms outerProducts_poly_zero
#print axioms outerProducts_value_zero
end
end MultiplicationBudget.BReflection.Kronecker
