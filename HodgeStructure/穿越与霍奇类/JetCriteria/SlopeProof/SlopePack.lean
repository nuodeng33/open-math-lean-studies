import SlopeStep

namespace SlopePack
open SlopeStep

variable (S : Data)

theorem absorb (q : ℕ) (hq : 2 ≤ q) (a : ℕ) : a+1 ≤ q^a := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left (q^n) hq
    omega

theorem decay {i k u L : ℕ} (hi : i ≤ k) (hL : L+u*i ≤ u*k) :
    S.q^i*(S.c*(L+1+S.b)) ≤ S.q^k*(S.c*(u+1+S.b)) := by
  let a := k-i
  have ha : k = i+a := by unfold a; omega
  rw [ha, Nat.pow_add, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [←Nat.mul_assoc, Nat.mul_comm (S.q^a) S.c, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hm := Nat.mul_le_mul_left (u+1+S.b) (absorb S.q S.growth a)
  rw [Nat.mul_comm (S.q^a)]
  rw [ha, Nat.mul_add] at hL
  rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul] at hm
  omega

theorem merged {i k m u L j d e f : ℕ} (hi : i ≤ k)
    (htop : m ≤ (u+S.b)*k) (hL : L+(u+S.b)*i = m)
    (hj : j ≤ L)
    (term : S.Branch i (S.c*(j+1)) (L-j) d e f) :
    d ≤ S.q^k*(S.c*((u+S.b)+1+S.b)) ∧ L ≤ j+e ∧ m ≤ u*i+j+f := by
  obtain ⟨hd,he,hf⟩ := S.terminal term
  rw [←Nat.mul_add, show j+1+(L-j+S.b) = L+1+S.b by omega] at hd
  have same := hL
  rw [Nat.add_mul] at same
  exact ⟨Nat.le_trans hd (decay S hi (Nat.le_trans (Nat.le_of_eq hL) htop)),
     by omega, by omega⟩

end SlopePack
