import BReflection.H00PackedProductIdentity
open Polynomial
namespace MultiplicationBudget.BReflection.Kronecker
noncomputable section

/-- Balanced coefficient-bound decoder of a packed natural. The leaves
are the actual digits. It bound-checks the unknown quotient rather than
requiring the expensive explicit modular correction polynomial in the
certificate source. A malformed packed quotient is rejected. -/
def packedDigitsBound (B M:ℕ) : ℕ→ℕ→Bool
  | 0,t=>Nat.ble t M
  | k+1,t=>packedDigitsBound B M k (t % B^(2^k)) &&
    packedDigitsBound B M k (t / B^(2^k))

def packedDigitsPoly (B:ℕ) : ℕ→ℕ→Polynomial ℕ
  | 0,t=>C t
  | k+1,t=>packedDigitsPoly B k (t % B^(2^k))+
    X^(2^k)*packedDigitsPoly B k (t / B^(2^k))

theorem packedDigitsPoly_eval (B k t:ℕ):
    (packedDigitsPoly B k t).eval B=t:=by
  induction k generalizing t with
  | zero=>simp [packedDigitsPoly]
  | succ k ih=>
    simp only [packedDigitsPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,ih]
    exact Nat.mod_add_div t (B^(2^k))

theorem packedDigitsPoly_mass (B M k t:ℕ) (h:packedDigitsBound B M k t=true):
    (packedDigitsPoly B k t).eval 1≤2^k*M:=by
  induction k generalizing t with
  | zero=>
    simpa [packedDigitsBound,packedDigitsPoly,Nat.ble_eq] using h
  | succ k ih=>
    simp only [packedDigitsBound,Bool.and_eq_true] at h
    simp only [packedDigitsPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,one_pow,one_mul]
    have h0:=ih (t % B^(2^k)) h.1
    have h1:=ih (t / B^(2^k)) h.2
    calc
      _≤2^k*M+2^k*M:=Nat.add_le_add h0 h1
      _=_:=by rw [pow_succ];ring

/-- A zero identity modulo p is certified by a single exact division of
the packed nonnegative coefficient sum by p, plus a balanced digit bound
on the actual quotient. It does not trust scalar divisibility alone,
which would not imply coefficientwise divisibility. -/
def checkProductListModZero (B p m D k M:ℕ) (L:List ProductTree):Bool :=
  decide (0<p) && decide (0<D) && productListValid m D L &&
  Nat.ble (productListOne L+1) B &&
  Nat.ble (p*(2^k*M)+1) B &&
  let q:=productListKron B L / p
  Nat.beq (productListKron B L) (p*q) && packedDigitsBound B M k q

theorem productList_modZero {R:Type*} [CommRing R] {p B m D k M:ℕ}
    [CharP R p] (x:Fin m→R) {L:List ProductTree}
    (h:checkProductListModZero B p m D k M L=true):
    productListRadix m D x L=0:=by
  let q:=productListKron B L / p
  have hc:0<p ∧ 0<D ∧ productListValid m D L=true ∧
      productListOne L+1≤B ∧ p*(2^k*M)+1≤B ∧
      productListKron B L=p*q ∧ packedDigitsBound B M k q=true:=by
    simpa [checkProductListModZero,q,Bool.and_eq_true,and_assoc,decide_eq_true_eq,Nat.ble_eq,Nat.beq_eq] using h
  rcases hc with ⟨_,hD,hL,hL1,hQ1,heq,hq⟩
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
    rw [hpoly,Polynomial.coeff_C_mul,Nat.cast_mul,CharP.cast_eq_zero R p,zero_mul]
  have hz:psiRadix m D x P=0:=by
    rw [psiRadix,Polynomial.sum_def]
    simp [hp]
  exact (psiRadix_productList m D x hD L hL).symm.trans hz

#print axioms productList_modZero
end
end MultiplicationBudget.BReflection.Kronecker
