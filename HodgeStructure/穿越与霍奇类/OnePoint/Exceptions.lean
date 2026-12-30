import AllDepths

namespace OnePoint

variable {p : ℕ} [Fact p.Prime]

def Forbidden (p : ℕ) : Prop :=
  ∀ u t : ZMod p, -u*t^2 = 1 →
    (u+1 + (u+1)^2*t^2).val < u.val

theorem blocked_three : Forbidden 3 := by
  unfold Forbidden
  decide

theorem blocked_seven : Forbidden 7 := by
  unfold Forbidden
  decide

/-- Any actual upper entry in the forbidden residue classes loses a prime. -/
theorem Forbidden.loss (h : Forbidden p) {u R : ℕ} {t : ℤ}
    (hR : p ∣ R) (ht : (1-((u+1 : ℕ) : ZMod p))*(t : ZMod p)^2 = 1) :
    p ∣ (Upper (u+1) R t).choose u := by
  have he : -(u : ZMod p) * (t : ZMod p)^2 = 1 := by
    push_cast at ht
    simpa only [show (1 : ZMod p) - (u+1) = -(u : ZMod p) by ring] using ht
  have hh : (Top (u+1) (t : ZMod p)).val < u % p := by
    unfold Top
    push_cast
    simpa only [ZMod.val_natCast] using h u t he
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := Upper (u+1) R t) (k := u) (p := p)
  rw [← ZMod.val_natCast p (Upper _ R t),upper_cast hR,Nat.choose_eq_zero_of_lt hh,
    zero_mul] at hm
  exact (hm.dvd_iff (dvd_refl _)).mpr (dvd_zero p)

def Wins (p u : ℕ) : Prop :=
  0 < u ∧ ∃ t : ℕ, p ∣ u*t^2+1 ∧ ¬ p ∣ (Upper (u+1) 0 t).choose u

theorem Forbidden.no_win (h : Forbidden p) : ¬∃ u, Wins p u := by
  rintro ⟨u,_,t,ht,H⟩
  apply H
  apply h.loss (dvd_zero p)
  rw [Int.cast_natCast]
  exact at_residue.mp ht

theorem length_two (h2 : 2 < p) (hp : p % 4 ≠ 3) : Wins p 1 := by
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp
    (ZMod.exists_sq_eq_neg_one_iff.mpr hp : IsSquare (-1 : ZMod p))
  have ht : (1 - ((1+1 : ℕ) : ZMod p)) * ((s.val : ℕ) : ZMod p)^2 = 1 := by
    rw [ZMod.natCast_zmod_val,← hs]
    push_cast
    ring
  refine ⟨Nat.lt_succ_self 0,s.val,at_residue.mpr ht,?_⟩
  rw [Nat.choose_one_right,←ZMod.natCast_eq_zero_iff, upper_cast (dvd_zero p),Int.cast_natCast]
  have hne : ((2 : ℕ) : ZMod p) ≠ 0 := of_small (by decide) h2
  have aux : Top (1+1) (s.val : ZMod p) = -((2 : ℕ) : ZMod p) := by
    unfold Top
    rw [ZMod.natCast_zmod_val,← hs]
    push_cast
    ring
  rw [aux]
  exact neg_ne_zero.mpr hne

/-- With zero divisor squares, precisely the odd primes 3 and 7 have no unit length. -/
theorem odd_exceptions (h2 : 2 < p) :
    (∃ u, Wins p u) ↔ p ≠ 3 ∧ p ≠ 7 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      exact blocked_three.no_win h
    · rintro rfl
      exact blocked_seven.no_win h
  · rintro ⟨h3,h7⟩
    by_cases hp : p % 4 = 3
    · have p7 : 7 < p := by omega
      obtain ⟨u,_,lo,_,_,H⟩ := first_length_all_depths hp p7
      obtain ⟨⟨t,ht⟩,hh⟩ := H 1 (by decide)
      exact ⟨u,by omega,t,by simpa using ht,hh t 0 ht (dvd_zero p)⟩
    · exact ⟨1,length_two h2 hp⟩

end OnePoint
