import SixthRatJetLiteral
import SixthRatDirectDiv

/-! Arithmetic modulo a power of the first letter. The other 42 letters
retain the base-64 encoding of the packet. Trimming inside a product
keeps its memory proportional to the terms below the requested order. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

def profile (p : RP) : Bool := expsLeR 43 31 p

def trim (n : ℕ) : RP → RP
  | [] => []
  | (m,c)::p => if Nat.ble (m%64) n then (m,c)::trim n p else trim n p

def line (n m : ℕ) (c : ℚ) : RP → RP
  | [] => []
  | (k,d)::p =>
    if Nat.ble ((m+k)%64) n then (m+k,c*d)::line n m c p else line n m c p

def mul (n : ℕ) : RP → RP → RP
  | [], _ => []
  | (m,c)::p, q => mergeRat (line n m c q) (mul n p q)

def const (c : ℚ) : RP := [(0,c)]
def atom (i d : ℕ) : RP := [(64^(i+1)+d,1)]

variable {A : Type} [CommRing A] [Algebra ℚ A]

def value (x : ℕ → A) (p : RP) := evalR 43 x p

theorem value_const (x : ℕ → A) (c : ℚ) : value x (const c)=algebraMap ℚ A c := by
  rw [value,const,evalR,evalR,evalMKey_zero,mul_one,add_zero]

theorem value_atom (x : ℕ → A) {i d : ℕ} (hi : i<42) (hd : d<64) :
    value x (atom i d)=x 0^d*x (i+1) := by
  rw [value,atom,evalR,evalR,map_one,one_mul,add_zero,evalMKey,pow_succ,
    Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt hd,zero_add,Nat.mod_eq_of_lt hd]
  rw [Nat.add_comm (64^i*64) d,Nat.add_mul_div_right _ _ (by decide : 0<64),
    Nat.div_eq_of_lt hd,zero_add]
  have a := evalMKey_single x 1 (by decide) 42 1 i hi
  rw [one_mul,pow_one,Nat.add_comm 1] at a
  rw [Nat.zero_add,a]

theorem value_trim (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0) :
    ∀ p, value x (trim n p)=value x p
  | [] => rfl
  | (m,c)::p => by
    rw [trim]
    split
    · change algebraMap ℚ A c*evalMKey x 43 0 m+value x (trim n p)=
        algebraMap ℚ A c*evalMKey x 43 0 m+value x p
      rw [value_trim x hn p]
    · rename_i h
      have hlt : n < m%64 := Nat.lt_of_not_ge (by simpa only [Nat.ble_eq] using h)
      have hv : evalMKey x 43 0 m=0 :=
        evalMKey_zero_high x n 43 0 0 m (by decide) hlt hn
      rw [value_trim x hn p]
      unfold value
      rw [evalR,hv,mul_zero,zero_add]

theorem line_eq (n m : ℕ) (c : ℚ) : ∀ q, line n m c q=trim n (mulTermRat m c q)
  | [] => rfl
  | (k,d)::p => by rw [line,mulTermRat,trim,line_eq n m c p]

theorem value_mul (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0) :
    ∀ p q, profile p=true → profile q=true → value x (mul n p q)=value x p*value x q
  | [], _, _, _ => by simp [mul,value,evalR]
  | (m,c)::p, q, hp, hq => by
    rw [profile,expsLeR,Bool.and_eq_true] at hp
    rw [mul,value,evalR_merge,line_eq]
    change value x (trim n (mulTermRat m c q))+value x (mul n p q)=_
    rw [value_trim x hn,value_mul x hn p q hp.2 hq]
    unfold value
    rw [evalR_mulTerm _ _ (by decide : 31+31≤63) hp.1 _ _ hq,evalR,add_mul]

theorem value_add (x : ℕ → A) (p q : RP) :
    value x (mergeRat p q)=value x p+value x q := evalR_merge _ _ _ _

theorem value_neg (x : ℕ → A) (p : RP) :
    value x (negRat p) = -value x p := evalR_neg _ _ _

theorem value_scale (x : ℕ → A) (p : RP) (c : ℚ) :
    value x (scaleRat c p)=algebraMap ℚ A c*value x p := evalR_scale _ _ _ _

#print axioms value_const
#print axioms value_atom
#print axioms value_trim
#print axioms value_mul
end MF25.ReflectionSixthPacket.Source.Calc
