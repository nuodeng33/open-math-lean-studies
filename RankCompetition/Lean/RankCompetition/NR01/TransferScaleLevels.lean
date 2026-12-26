module

public import RankCompetition.NR01.TransferScaleLinks

/-! Examples of the scale obstruction. At odd orders all
dyadic scales occur. At prime orders every length d at least
two with d² below n occurs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n k d : ℕ}

lemma Hit.divisor (hk : 2 ≤ k) (hn : 2*k < n) (hp : Nat.Coprime k n) :
    Hit n k (n/k) := by
  have hk' : 0 < k := by omega
  have ht := Nat.div_mul_le_self n k
  refine ⟨hp,(Nat.le_div_iff_mul_le hk').mpr hn.le,ht.lt_of_ne ?_,?_⟩
  · intro he
    have hd : k ∣ n := ⟨n/k,by rw [Nat.mul_comm];exact he.symm⟩
    have : k = 1 := by simpa only [Nat.Coprime,Nat.gcd_eq_left hd] using hp
    omega
  exact (Nat.div_lt_iff_lt_mul hk').mp (Nat.lt_succ_self _)

lemma Hit.dyadic (ho : Odd n) {a : ℕ} (ha : 1 ≤ a) (hn : 2*2^a < n) :
    Hit n (2^a) (n / 2^a) :=
  Hit.divisor (Nat.pow_le_pow_right (by decide : 0 < 2) ha) hn
    ((Nat.coprime_two_left.mpr ho).pow_left a)

lemma Hit.prime (hp : n.Prime) (hd : 2 ≤ d) (hs : d*d < n) :
    Hit n (n/d) d := by
  have hd' : 0 < d := by omega
  have hl : d < n := (Nat.le_mul_of_pos_right d hd').trans_lt hs
  have h₁ : d ≤ n/d := (Nat.le_div_iff_mul_le hd').mpr hs.le
  have h₂ : n/d < n := Nat.div_lt_self hp.pos hd
  have h₃ : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self _)
  have h₄ := Nat.div_mul_le_self n d
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h₂)).symm
  refine ⟨hc,hd,?_,?_⟩
  · rw [Nat.mul_comm]
    apply h₄.lt_of_ne
    intro he
    have hm := (hp.eq_one_or_self_of_dvd d ⟨n/d,by rw [Nat.mul_comm];exact he.symm⟩)
    omega
  rw [Nat.add_mul,one_mul,Nat.mul_comm d]
  rw [Nat.add_mul,one_mul] at h₃
  omega

end RankCompetition.NR01.Transfer.Scale
