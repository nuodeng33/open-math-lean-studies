import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Width, effective order and distinct leading powers. -/
namespace WidthTransfer

def cut (A c : ℕ) := (A-2)/c
def rem (A c : ℕ) := A-c*cut A c
def width (b R : ℕ) := (b+R-1)/R
def high (b c R : ℕ) := (b*c+1)*(R+1)
def cost (b c i j : ℕ) := b*i+(b*c+1)*j
def tail (b δ : ℕ) := (δ-2)*b+2

theorem lengths {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    1 ≤ 2*a-2 ∧ 2*a-2+2 ≤ a*m := by
  have h := Nat.mul_le_mul_left a hm
  rw [Nat.mul_two] at h
  omega

theorem split {A c : ℕ} (hc : 1 ≤ c) (h : c+2 ≤ A) :
    1 ≤ cut A c ∧ 2 ≤ rem A c ∧ rem A c ≤ c+1 ∧
    A=c*cut A c+rem A c := by
  have h₁ := Nat.mod_lt (A-2) hc
  have h₂ := Nat.mod_add_div (A-2) c
  have h₃ := (Nat.le_div_iff_mul_le hc).2
    (show 1*c ≤ A-2 by omega)
  unfold rem cut
  omega

theorem shorter {b k R : ℕ} (hR : 1 ≤ R) (hb : 1 ≤ b) :
    k < width b R ↔ k*R < b := by
  unfold width
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hR, Nat.succ_mul]
  omega

theorem high_enough {A b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (h : c+2 ≤ A)
    (q : ℕ) :
    b*A+q ≤ high b c (cut A c) + (b-2+q) := by
  obtain ⟨hp,_,hδ,hA⟩ := split hc h
  have ht := Nat.mul_le_mul_left b hδ
  rw [Nat.mul_add, Nat.mul_one] at ht
  rw [congrArg (b * ·) hA, Nat.mul_add, ← Nat.mul_assoc]
  unfold high
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

theorem terminal {A b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (h : c+2 ≤ A)
    (q : ℕ) :
    2 ≤ tail b (rem A c) ∧
    b*A+q = b*c*cut A c + b + (b-2+q) + tail b (rem A c) := by
  obtain ⟨_,hδ,_,hA⟩ := split hc h
  rw [congrArg (b * ·) hA, Nat.mul_add, ← Nat.mul_assoc]
  unfold tail
  rw [Nat.sub_mul, Nat.mul_comm (rem A c) b]
  have := Nat.mul_le_mul_right b hδ
  rw [Nat.mul_comm (rem A c) b] at this
  omega

theorem residue {b j : ℕ} (c i : ℕ) (hj : j < b) :
    cost b c i j % b = j := by
  unfold cost
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem separate {b c R k i j i' j' : ℕ} (hb : 1 ≤ b) (hR : 1 ≤ R)
    (hk : k < width b R) (hj : j ≤ k*R) (hj' : j' ≤ k*R)
    (he : cost b c i j = cost b c i' j') : i = i' ∧ j = j' := by
  have hs := (shorter hR hb).1 hk
  have h := congrArg (· % b) he
  rw [residue _ _ (hj.trans_lt hs),residue _ _ (hj'.trans_lt hs)] at h
  subst j'
  exact ⟨Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he),rfl⟩

end WidthTransfer
