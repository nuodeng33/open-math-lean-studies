import Std

/-!
The arithmetic step in KummerInput/196. The entries of l are orders
of cyclic factors of the discriminant group. Its subgroup killed by d
has order killed d l, and its index is index d l.
-/
namespace Transfer

def order : List Nat → Nat
  | [] => 1
  | a::l => a * order l

def killed (d : Nat) : List Nat → Nat
  | [] => 1
  | a::l => Nat.gcd d a * killed d l

def index (d : Nat) : List Nat → Nat
  | [] => 1
  | a::l => (a / Nat.gcd d a) * index d l

theorem killed_divides (d : Nat) (l : List Nat) :
    killed d l ∣ d ^ l.length := by
  induction l with
  | nil => simp [killed]
  | cons a l ih =>
    rw [killed,List.length_cons,Nat.pow_succ,Nat.mul_comm (d ^ l.length)]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left d a) ih

theorem order_factor (d : Nat) (l : List Nat) :
    order l = killed d l * index d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [order,killed,index,ih]
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_right d a)
    calc
      a * (killed d l * index d l) =
          ((a / Nat.gcd d a) * Nat.gcd d a) * (killed d l * index d l) :=
        congrArg (fun z => z * (killed d l * index d l)) h.symm
      _ = _ := by ac_rfl

theorem denominator (d : Nat) (l : List Nat) (m : Nat) (hm : index d l ∣ m) :
    order l ∣ d ^ l.length * m := by
  rw [order_factor d l]
  exact Nat.mul_dvd_mul (killed_divides d l) hm

theorem eight (d : Nat) (l : List Nat) (h : l.length = 8) (m : Nat)
    (hm : index d l ∣ m) : order l ∣ d ^ 8 * m := by
  simpa only [h] using denominator d l m hm

theorem limited (d : Nat) (hd : 0 < d) (l : List Nat)
    (m b : Nat) (hm : index d l ∣ m) (h : 0 < m) (hb : m ≤ b) :
    order l ≤ d ^ l.length * b := by
  have hh := Nat.mul_pos (Nat.pow_pos hd (n:=l.length)) h
  exact Nat.le_trans (Nat.le_of_dvd hh (denominator d l m hm)) (Nat.mul_le_mul_left _ hb)

#print axioms killed_divides
#print axioms order_factor
#print axioms denominator
#print axioms eight
#print axioms limited
end Transfer
