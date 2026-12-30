import TraversalArithmetic.Odd

namespace TraversalArithmetic

open Finset

def digitJump {p : ℕ} (hp : 0 < p) (x a : ℕ) (i : Fin p) : Fin p :=
  ⟨(x+a*i.val)%p,Nat.mod_lt _ hp⟩

theorem jump_perm {p : ℕ} (hp : 0 < p) (x a : ℕ) (ha : a.Coprime p) :
    Function.Bijective (digitJump hp x a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j eq
  have h : x + a*i.val ≡ x + a*j.val [MOD p] := congrArg Fin.val eq
  have he : i.val ≡ j.val [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime ha.symm (h.add_left_cancel' x)
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
  exact Fin.ext he

theorem lift_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a t i : ℕ) :
    a * (t + i*q) % (p*q) = (a*t)%q + ((a*t/q + a*i)%p)*q := by
  let b := a*t/q + a*i
  have hx : a * (t + i*q) =
      (a*t)%q + (b%p)*q + (p*q)*(b/p) := by
    calc
      _ = (a*t)%q + (a*t / q + a*i)*q := by
        have hr := Nat.mod_add_div (a*t) q
        rw [Nat.add_mul,← Nat.add_assoc, Nat.mul_comm (a*t / q),hr]
        ring
      _ = _ := by
        change (a*t)%q + b*q = _
        conv_lhs => arg 2; arg 1; rw [← Nat.mod_add_div b p]
        ring
  have ht : (a*t)%q + (b%p)*q < p*q := by
    have h₀ := Nat.mod_lt (a*t) hq
    have h₁ := Nat.mul_le_mul_right q (show b%p+1 ≤ p from Nat.mod_lt _ hp)
    rw [Nat.add_mul,one_mul] at h₁
    omega
  rw [hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

theorem sum_lifts {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a t : ℕ) (ha : a.Coprime p) :
    ∑ i : Fin p, (a * (t + i.val*q) % (p*q)) =
      p * ((a*t)%q) + (∑ i : Fin p, i.val) * q := by
  let e := Equiv.ofBijective _ (jump_perm hp (a*t/q) a ha)
  have he := Fintype.sum_equiv e (fun i : Fin p => (a*t/q+a*i.val)%p)
    (fun j : Fin p => j.val) (fun _ => rfl)
  simp_rw [lift_one hp hq]
  rw [sum_add_distrib,← sum_mul,he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

def digitNat (m a t : ℕ) : Bit := ↑(a*t % m)

theorem bit_odd {p : ℕ} (ho : p%2=1) : (↑p : Bit)=1 := by
  have h : (↑p : Bit)=↑(1:ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show p % 2 = 1 % 2 by omega)
  simpa using h

theorem reduce_digit {p q : ℕ} (ho : p%2=1) (hq : 0 < q)
    (a t : ℕ) (ha : a.Coprime p) :
    ∑ i : Fin p, digitNat (p*q) a (t+i.val*q) =
      digitNat q a t + (↑(∑ i : Fin p, i.val) : Bit)*↑q := by
  unfold digitNat
  rw [← Nat.cast_sum,sum_lifts (show 0 < p by omega) hq a t ha,Nat.cast_add,
     Nat.cast_mul,Nat.cast_mul,bit_odd ho,one_mul]

variable {I : Type*} [Fintype I] {p : ℕ}

theorem reduce_level {q : ℕ} (ho : p%2=1) (hq : 0 < q) (hd : p ∣ q)
    (a : I → ℕ) (ha : ∀ i, (a i).Coprime p) (hI : Fintype.card I % 2 = 0)
    (e : Bit) (he : ∀ t, t%p ≠ 0 → ∑ i, digitNat (p*q) (a i) t = e)
    (t : ℕ) (ht : t%p ≠ 0) : ∑ i, digitNat q (a i) t = e := by
  have hz (j : Fin p) : (t + j.val*q)%p ≠ 0 := by
    obtain ⟨k, rfl⟩ := hd
    rw [show j.val * (p*k) = p * (j.val*k) by ring, Nat.add_mul_mod_self_left]
    exact ht
  have hc : (↑(Fintype.card I) : Bit) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hI)
  have hs := sum_congr (s₁:=(univ : Finset (Fin p))) rfl
    (fun j _ => he (t+j.val*q) (hz j))
  rw [sum_comm] at hs
  simp_rw [reduce_digit ho hq _ _ (ha _)] at hs
  rw [sum_add_distrib, sum_const, sum_const, card_univ,card_univ, Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,hc,zero_mul,add_zero,bit_odd ho,one_mul] at hs
  exact hs

theorem fill_nonunits (ho : p%2=1) (a : I → ℕ) (ha : ∀ i, (a i).Coprime p)
    (hI : Fintype.card I % 2 = 0) (k : ℕ) (e : Bit)
    (he : ∀ t, t%p ≠ 0 → ∑ i, digitNat (p^k) (a i) t = e)
    (t : ℕ) (ht : t%(p^k) ≠ 0) : ∑ i, digitNat (p^k) (a i) t = e := by
  induction k generalizing t with
  | zero => simp at ht; omega
  | succ k ih =>
    by_cases h : t%p ≠ 0
    · exact he t h
    obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero (not_not.mp h)
    rw [pow_succ',Nat.mul_mod_mul_left] at ht
    have hu : u%(p^k) ≠ 0 := by intro hz; simp [hz] at ht
    have hk : p ∣ p^k := by
      cases k with
      | zero => simp at hu; omega
      | succ k => rw [pow_succ]; exact dvd_mul_left _ _
    rw [pow_succ'] at he
    have hlow := ih (reduce_level ho (pow_pos (by omega) k) hk a ha hI e he) u hu
    refine (sum_congr rfl ?_).trans hlow
    intro i _
    unfold digitNat
    rw [pow_succ',Nat.mul_left_comm,Nat.mul_mod_mul_left,Nat.cast_mul,bit_odd ho,one_mul]


theorem pow_odd (ho : p%2=1) (k : ℕ) : p^k%2=1 := by
  rw [Nat.pow_mod,ho,one_pow]
  rfl

theorem odd_power_end (ho : p%2=1) (k : ℕ) (hn : 1 < p^k) (a : I → ℕ)
    (ha : ∀ i, (a i).Coprime p) (hs : Apart (fun i => (a i : ZMod (p^k))))
    (hI : Fintype.card I % 2 = 0) (hi : 1 < Fintype.card I)
    (e : Bit) (he : ∀ t, t%p ≠ 0 → ∑ i, digitNat (p^k) (a i) t = e) :
    (p^k)^2 ≤ Fintype.card I ^ Fintype.card I ∧
      (Fintype.card I ≤ 8 → p^k ≤ 864) := by
  have : Fact (1 < p^k) := ⟨hn⟩
  let b := fun i => ZMod.unitOfCoprime (a i) ((ha i).pow_right k)
  have hb : Apart (fun i => (b i : ZMod (p^k))) := by
    simpa only [b,ZMod.coe_unitOfCoprime] using hs
  have hg (y : ZMod (p^k)) (hy : y ≠ 0) :
      ∑ i, Digit ((b i : ZMod (p^k))*y) = e := by
    have h₀ : y.val % (p^k) ≠ 0 := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt y)]
      exact (ZMod.val_pos.mpr hy).ne'
    refine (sum_congr rfl ?_).trans (fill_nonunits ho a ha hI k e he _ h₀)
    intro i _
    have eq : (b i : ZMod (p^k))*y = (↑(a i*y.val) : ZMod (p^k)) := by
      simp [b]
    rw [eq,Digit,ZMod.val_natCast]
    rfl
  exact ⟨odd_sparse (pow_odd ho k) b hb hi e hg,
         fun h => odd_eight (pow_odd ho k) b hb hi h e hg⟩

end TraversalArithmetic
