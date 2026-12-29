module

public import RankCompetition.TR05.JetTwinDigits
public import RankCompetition.TR05.JetClusterBatch

/-!
Recover all row sums from packed accumulation. A global bound prevents carries.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Cluster.Packed

open Twin.Check

variable {n a b N r : ℕ}

def get (x i : ℕ) := (x >>> (16*i)) % 65536
def packed (f g : ℕ → ℕ) (n : ℕ) := Twin.Check.total (fun i => g i <<< (16*f i)) n
def lowered (f g : ℕ → ℕ) (e : ℕ) := if f e=0 then 0 else g e
def atZero (f g : ℕ → ℕ) (e : ℕ) := if f e=0 then g e else 0
def rest (f : ℕ → ℕ) (e : ℕ) := f e - 1

theorem get_zero (x : ℕ) : get x 0 = x % 65536 := by simp [get]
theorem get_succ (x i : ℕ) : get x (i+1) = get (x / 65536) i := by
  rw [get,get,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul,Nat.mul_succ,add_comm,pow_add]
  rfl

theorem shift (f g : ℕ → ℕ) (i : ℕ) :
    g i <<< (16*f i) = atZero f g i + 65536*(lowered f g i <<< (16*rest f i)) := by
  by_cases he : f i=0
  · simp [he,atZero,lowered]
  simp only [atZero,lowered,rest,ite_eq_right he,zero_add,Nat.shiftLeft_eq]
  conv_lhs => rw [show f i=f i-1+1 by omega,Nat.mul_succ,pow_add]
  rw [mul_comm 65536,← mul_assoc]
  rfl

theorem split (f g : ℕ → ℕ) (n : ℕ) :
    packed f g n = Twin.Check.total (atZero f g) n + 65536*packed (rest f) (lowered f g) n := by
  unfold packed
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Twin.Check.total,ih,shift f g n]
    omega

theorem bounded {f g : ℕ → ℕ} (he : ∀ i, f i ≤ g i) (n : ℕ) :
    Twin.Check.total f n ≤ Twin.Check.total g n := by
  rw [← Twin.Check.mass,← Twin.Check.mass]
  exact sum_le_sum fun _ _ => he _

theorem amount (f g : ℕ → ℕ) (hg : Twin.Check.total g n < 65536) (i : ℕ) :
    get (packed f g n) i = ∑ t : Fin n, if f t.val = i then g t.val else 0 := by
  induction i generalizing f g with
  | zero =>
    have hm : Twin.Check.total (atZero f g) n < 65536 := lt_of_le_of_lt
      (bounded (fun _ => by unfold atZero;split <;> simp) _) hg
    rw [split,get_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm,← Twin.Check.mass]
    rfl
  | succ i ih =>
    have hm : Twin.Check.total (atZero f g) n < 65536 := lt_of_le_of_lt
      (bounded (fun _ => by unfold atZero;split <;> simp) _) hg
    rw [split]
    rw [get_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hm,zero_add]
    rw [ih (rest f) (lowered f g)
      (lt_of_le_of_lt (bounded (fun _ => by unfold lowered;split <;> simp) _) hg)]
    refine sum_congr rfl fun t _ => ?_
    unfold rest lowered
    split_ifs <;> first | rfl | omega

end RankCompetition.TR05.Jet.Cluster.Packed
