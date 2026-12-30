import FirstLength
import Mathlib.Data.Nat.Choose.Lucas

namespace OnePoint

variable {p u : ℕ} [Fact p.Prime]

/-- Compute a lift without an inverse modulo a varying power. -/
def next (p u t : ℕ) : ℕ := t * (1 + ((p + 1) / 2) * (u * t^2 + 1))

omit [Fact p.Prime] in
theorem next_identity (hp : p % 4 = 3) (u t : ℕ) :
    (u * (next p u t)^2 + 1) + (u * t^2 + 1)*p =
      (u * t^2 + 1)^2 * (p + 1 + ((p + 1) / 2)^2 * u * t^2) := by
  unfold next
  set c := (p + 1)/2
  have hc : 2*c = p+1 := by omega
  calc
    _ = (u * t^2 + 1)^2 * (2*c + c^2*u*t^2) := by
      have he := congrArg (fun z : ℕ => (u * t^2 + 1)*z) hc
      nlinarith only [he]
    _ = _ := by rw [hc]

omit [Fact p.Prime] in
theorem next_lift (hp : p % 4 = 3) {a t : ℕ} (ha : 0 < a) (h : p^a ∣ u*t^2+1) :
    p^(a+1) ∣ u * (next p u t)^2 + 1 := by
  have h₁ : p^(a+1) ∣ (u * t^2 + 1)*p := by
    rw [pow_succ]
    exact mul_dvd_mul_right h p
  rw [Nat.dvd_add_iff_left h₁, next_identity hp u t]
  apply dvd_mul_of_dvd_left
  have h₂ := pow_dvd_pow p (show a+1 ≤ a*2 by omega)
  rw [pow_mul] at h₂
  exact h₂.trans (pow_dvd_pow_of_dvd h _)

theorem at_residue {t : ℕ} :
    p ∣ u*t^2+1 ↔ (1 - ((u+1 : ℕ) : ZMod p)) * (t : ZMod p)^2 = 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (1 : ZMod p) - (u+1) = -(u : ZMod p) by ring]
  rw [neg_mul, neg_eq_iff_add_eq_zero]

theorem First.lift (h : First p u) (hp : p % 4 = 3) (a : ℕ) :
    ∃ t : ℕ, p^a ∣ u*t^2+1 := by
  obtain ⟨s,hs⟩ := h.witness hp
  have hh : p ∣ u*s.val^2+1 := by
    rw [at_residue, ZMod.natCast_zmod_val]
    exact hs
  induction a with
  | zero => exact ⟨s.val,by simp⟩
  | succ a ih =>
    by_cases hz : a = 0
    · exact ⟨s.val,by simpa [hz] using hh⟩
    · obtain ⟨t,ht⟩ := ih
      exact ⟨next p u t,next_lift hp (by omega) ht⟩

theorem digit {a : ℕ} {x : ZMod p} (ha : (a : ZMod p) = x) (hx : u ≤ x.val) :
    ¬ p ∣ a.choose u := by
  have hl := lt_of_le_of_lt hx x.val_lt
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := u) (p := p)
  rw [Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,Nat.choose_zero_right,mul_one,
    ← ZMod.val_natCast p a,ha] at hm
  rw [hm.dvd_iff (dvd_refl p)]
  exact choose_nonzero hx

/-- Ordinary integral upper entry, using a square over the integers. -/
def Upper (n R : ℕ) (t : ℤ) : ℕ := n + ((n+1 : ℤ)*R - n*t).natAbs^2

theorem upper_cast {R : ℕ} (hp : p ∣ R) (n : ℕ) (t : ℤ) :
    (Upper n R t : ZMod p) = Top n (t : ZMod p) := by
  let z := (n+1 : ℤ)*R - n*t
  have h₁ := congrArg (fun a : ℤ => (a : ZMod p)) (Int.natAbs_sq z)
  change ((((z.natAbs : ℤ)^2 : ℤ) : ZMod p)) = ((z^2 : ℤ) : ZMod p) at h₁
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow] at h₁
  unfold Upper Top
  rw [Nat.cast_add,Nat.cast_pow,h₁]
  dsimp only [z]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff R p).mpr hp]
  ring

theorem First.integral_choose (h : First p u) (hp : p % 4 = 3) (p7 : 7 < p)
    {R : ℕ} (hR : p ∣ R) {t : ℤ} (ht : (1-((u+1 : ℕ) : ZMod p))*(t : ZMod p)^2 = 1) :
    ¬ p ∣ (Upper (u+1) R t).choose u :=
  digit (upper_cast hR _ t) (h.above hp p7 ht)

/-- Uniform first length, arbitrary congruence depth, exact binomial tests. -/
theorem first_length_all_depths (hp : p % 4 = 3) (p7 : 7 < p) :
    ∃ u, First p u ∧ 2 ≤ u+1 ∧ u+1 ≤ p ∧
      (∀ n, 2 ≤ n → Feasible p n → u+1 ≤ n) ∧
      ∀ a : ℕ, 0 < a → (∃ t : ℕ, p^a ∣ u*t^2+1) ∧
        ∀ t R : ℕ, p^a ∣ u*t^2+1 → p ∣ R → ¬ p ∣ (Upper (u+1) R t).choose u := by
  obtain ⟨u,h,lo,hi,_,min₀,_⟩ := optimal p7 hp
  refine ⟨u,h,lo,hi,min₀,fun a ha => ⟨h.lift hp a,?_⟩⟩
  intro t R ht hr
  have ht₁ := (dvd_pow_self p ha.ne').trans ht
  apply h.integral_choose hp p7 hr
  rw [Int.cast_natCast]
  exact at_residue.mp ht₁

end OnePoint
