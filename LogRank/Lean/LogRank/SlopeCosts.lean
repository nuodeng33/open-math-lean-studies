module

public import LogRank.SlopeBase

/-! Row and column losses, followed by the two costs of the protocol.
All powers of the base remain symbolic in the arithmetic bounds. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Slope

variable {B r : ℕ}

private theorem pad {x n : ℕ} (hb : 2^40 ≤ B)
    (hx : x ≤ 40*B^3*(8*B^n)+1) : x ≤ B^(n+4) := by
  have hp : 0 < B := by omega
  have hh : 0 < B^(n+3) := Nat.pow_pos hp
  rw [show 40*B^3*(8*B^n) = 320*B^(n+3) by rw [pow_add]; ring] at hx
  rw [show n+4=n+3+1 by omega,pow_succ']
  have := Nat.mul_le_mul_right (B^(n+3)) (show 321 ≤ B by omega)
  omega

private theorem degree (hb : 2^40 ≤ B) (e : ℕ) :
    Beacon.depth (B^3) (B^22) (B^e) ≤ B^(28+e+1) := by
  have hp : 0 < B := by omega
  have ht : B^e+1 ≤ 2*B^e := by
    have : 0 < B^e := Nat.pow_pos hp
    omega
  calc
    _ ≤ 2^33*(B^3)^2*B^22*(2*B^e) := Nat.mul_le_mul_left _ ht
    _ = 2^34*B^(28+e) := by
      rw [← pow_mul,mul_assoc (2^33) (B^_),← pow_add,mul_mul_mul_comm,← pow_add,← pow_succ]
    _ ≤ B*B^(28+e) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' B _).symm

private theorem charge_bound {e l u n : ℕ} (hb : 2^40 ≤ B)
    (he : 28+e+1+(l+1) ≤ n) (hu : u ≤ n) :
    Beacon.rows (B^3) (B^22) (B^e) (B^l) (B^u) ≤ B^(n+4) ∧
    Beacon.cols (B^3) (B^u) ≤ B^(u+4) := by
  have h₀ : 0 < B := by omega
  have ht : B^l+2 ≤ B^(l+1) := by
    have : 0 < B^l := Nat.pow_pos h₀
    have hh := Nat.mul_le_mul_right (B^l) (show 3 ≤ B by omega)
    rw [pow_succ']
    omega
  have hx := Nat.mul_le_mul (degree hb e) ht
  rw [← pow_add] at hx
  have hd := hx.trans (Nat.pow_le_pow_right h₀ he)
  have hs := Nat.pow_le_pow_right h₀ hu
  have hh : 0 < B^u := Nat.pow_pos h₀
  rw [Beacon.rows,Beacon.cols,← mul_assoc 4 10]
  refine ⟨pad hb ?_,pad hb ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left (40*B^3) (by omega)) 1
  exact le_trans (Nat.mul_le_mul_left (40*B^3) (by omega)) (Nat.le_succ _)

theorem charges (hb : 2^40 ≤ B) :
    Beacon.rows (B^3) (B^22) (B^54864) (B^8030) ((B^470)^133) ≤ B^62980 ∧
    Beacon.cols (B^3) ((B^470)^133) ≤ B^62514 := by
  rw [← pow_mul]
  have hc := charge_bound (e := 54864) (l := 8030) (u := 470*133) (n := 62976)
    hb (by decide) (by decide)
  simpa only [Nat.reduceAdd,Nat.reduceMul] using hc

private theorem protocol_bound {m n u : ℕ} (hb : 2^40 ≤ B) (hc : r+1 ≤ 2^(B^3))
    (hm : m ≤ n) (hn : 4 ≤ n) (hu : 3+n+1 ≤ u) :
    height r*((B^n+1)+height r)+2+
    (height r*((B^m+1)+height r)+1) ≤ B^u := by
  have he : 0 < B := by omega
  apply le_trans _ (Nat.pow_le_pow_right he hu)
  have hx : height r ≤ 2*B^3 := by
    have ht := height_mono ((Nat.le_add_right r 1).trans hc)
    change height r ≤ Nat.log 2 (2^(B^3))+1 at ht
    rw [Nat.log_pow (by decide)] at ht
    have h₀ : 0 < B^3 := Nat.pow_pos he
    omega
  have hh : 2*B^3 ≤ B^n := (Nat.mul_le_mul_right _ (show 2 ≤ B by omega)).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right he hn)
  have hl := Nat.pow_le_pow_right he hm
  have hs : 4 ≤ B^n := le_trans (by omega : 4 ≤ B) (Nat.le_self_pow (by omega) _)
  have hr' := Nat.mul_le_mul hx
    (show (B^n+1+height r)+(B^m+1+height r) ≤ 6*B^n by omega)
  rw [mul_add,show 2*B^3*(6*B^n) = 12*B^(3+n) by
    rw [mul_mul_mul_comm,← pow_add,show 2*6 = 12 by decide]] at hr'
  have hp : 32*B^(3+n) ≤ B^(3+n+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hl' : 0 < B^(3+n) := Nat.pow_pos he
  omega

theorem total_cost (hb : 2^40 ≤ B) (hc : r+1 ≤ 2^(B^3)) :
    height r*((B^62980+1)+height r)+2+
    (height r*((B^62514+1)+height r)+1) ≤ B^63000 := by
  exact protocol_bound (m := 62514) (n := 62980) (u := 63000)
    hb hc (by decide) (by decide) (by decide)

end LogRank.Slope
