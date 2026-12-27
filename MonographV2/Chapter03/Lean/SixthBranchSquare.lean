import SixthBranchTrim

/-! Compare an output in the square-root letter with the original
printed table. The checked rows have no letters beyond slot 16. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

def rootPart (k : ℕ) := digit64 k 4 * 64^4

def rootOK (k : ℕ) : Bool :=
  mkeyExpsLe 17 31 k && mkeyExpsLe 42 31 k && mkeyExpsLe 42 31 (rootPart k) &&
    Nat.blt (digit64 k 4) 64

def rooted : RP → RP
  | [] => []
  | (m,c)::p => ((m+rootPart m)*64,c)::rooted p

def tableOK : RP → Bool
  | [] => true
  | (m,_)::p => rootOK m && tableOK p

variable {A : Type} [CommRing A]

def square (x : ℕ → A) (r : ℕ) (j : ℕ) := if j=r then x j^2 else x j

theorem away (x : ℕ → A) (r : ℕ) :
    ∀ (n i k : ℕ), r < i → evalMKey (square x r) n i k=evalMKey x n i k
  | 0,_,_,_ => rfl
  | n+1,i,k,h => by
    rw [evalMKey,evalMKey,square,ite_eq_right h.ne',away x r n _ _ (by omega)]

theorem at_square (x : ℕ → A) :
    ∀ (n i j k : ℕ), j<n →
      evalMKey (square x (i+j)) n i k=evalMKey x n i k*x (i+j)^(digit64 k j)
  | 0,_,_,_,h => by omega
  | n+1,i,0,k,_ => by
    rw [Nat.add_zero,evalMKey,evalMKey,square,ite_eq_left rfl,away x i n _ _ (by omega),
      digit64,←pow_mul,Nat.mul_comm,pow_mul]
    ring
  | n+1,i,j+1,k,h => by
    rw [evalMKey,evalMKey,square,ite_eq_right (by omega : i ≠ i+(j+1)),
      show i+(j+1)=i+1+j by omega,at_square x n _ j _ (by omega),digit64,mul_assoc]

theorem agree (x y : ℕ → A) :
    ∀ (n i k r : ℕ), mkeyExpsLe r 31 k=true →
      (∀ j<r, y (i+j)=x (i+1+j)) →
      evalMKey y n i k=evalMKey x n (i+1) k
  | 0,_,_,_,_,_ => rfl
  | _+1,_,k,0,h,_ => by
    rw [mkeyExpsLe,Nat.beq_eq] at h
    rw [h,evalMKey_zero,evalMKey_zero]
  | n+1,i,k,r+1,h,e => by
    rw [mkeyExpsLe,Bool.and_eq_true] at h
    have hh (j) (hj : j<r) : y (i+1+j)=x (i+1+1+j) := by
      simpa only [show i+(j+1)=i+1+j by omega,show i+1+(j+1)=i+1+1+j by omega] using
        e (j+1) (by omega)
    rw [evalMKey,evalMKey,show y i=x (i+1) from e 0 (by omega),agree x y n _ _ r h.2 hh]

theorem rooted_key (x y : ℕ → A) (h : ∀ j<17, y j=square x 5 (j+1))
    (k : ℕ) (hk : rootOK k=true) :
    evalMKey x 43 0 ((k+rootPart k)*64)=evalMKey y 42 0 k := by
  simp only [rootOK,Bool.and_eq_true,Nat.blt_eq] at hk
  have e (j) (hj : j<17) : y (0+j)=square x 5 (0+1+j) := by
    rw [Nat.zero_add,h j hj,Nat.zero_add,Nat.add_comm j]
  rw [evalMKey,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0<64),pow_zero,one_mul,
    evalMKey_add_of_le _ (by decide : 31+31≤63) _ _ _ _ hk.1.1.2 hk.1.2,
    agree _ _ 42 0 k 17 hk.1.1.1 e]
  change _=evalMKey (square x (1+4)) 42 1 k
  rw [at_square x 42 1 4 k (by decide),rootPart,evalMKey_single x _ hk.2 _ _ _ (by decide)]

variable [Algebra ℚ A]

theorem value_rooted (x y : ℕ → A) (h : ∀ j<17, y j=square x 5 (j+1)) :
    ∀ p : RP, tableOK p=true → value x (rooted p)=evalR 42 y p
  | [],_ => rfl
  | (k,c)::p,hp => by
    rw [tableOK,Bool.and_eq_true] at hp
    have e := value_rooted x y h p hp.2
    unfold value at e ⊢
    rw [rooted,evalR,evalR,rooted_key x y h k hp.1,e]

#print axioms at_square
#print axioms rooted_key
#print axioms value_rooted
end MF25.ReflectionSixthPacket.Source.Calc
