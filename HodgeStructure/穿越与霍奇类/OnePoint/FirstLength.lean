import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OnePoint

variable {p u : ℕ} [Fact p.Prime]

/-- Least nonsquare, including the fact that zero is a square. -/
structure First (p u : ℕ) : Prop where
  nonresidue : ¬ IsSquare (u : ZMod p)
  smaller : ∀ a : ℕ, a < u → IsSquare (a : ZMod p)

theorem not_neg_one (hp : p % 4 = 3) : ¬ IsSquare (-1 : ZMod p) :=
  fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp

theorem first_exists (hp : p % 4 = 3) : ∃ u, First p u := by
  classical
  have h : ∃ a : ℕ, ¬ IsSquare (a : ZMod p) :=
    ⟨(-1 : ZMod p).val, by rw [ZMod.natCast_zmod_val]; exact not_neg_one hp⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro a ha
  by_contra hbad
  exact (Nat.not_le_of_lt ha) (Nat.find_min' h hbad)

theorem of_small {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 :=
  fun e => (Nat.not_le_of_lt h) <| Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp e)

theorem First.two_le (h : First p u) : 2 ≤ u := by
  by_contra he
  apply h.nonresidue
  rcases show u = 0 ∨ u = 1 by omega with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem sum_forbidden (hp : p % 4 = 3) {a b : ℕ}
    (ha : IsSquare (a : ZMod p)) (hb : IsSquare (b : ZMod p)) (b0 : 0 < b)
    (hlt : b < p) (hs : a + b = p) : False := by
  have h₂ : (a : ZMod p) + (b : ZMod p) = 0 := by
    rw [← Nat.cast_add, hs, ZMod.natCast_self]
  have h₃ : (a : ZMod p) = -b := eq_neg_of_add_eq_zero_left h₂
  apply not_neg_one hp
  have hs₁ := ha.mul hb.inv
  rw [h₃, neg_mul, mul_inv_cancel₀ (of_small b0 hlt)] at hs₁
  exact hs₁

theorem First.next_square (h : First p u) (h4 : 4 ≤ u) : IsSquare ((u + 1 : ℕ) : ZMod p) := by
  have h2 := h.smaller 2 (by omega)
  by_cases he : u % 2 = 0
  · have heq : 2 * (u / 2) = u := by omega
    exact False.elim <| h.nonresidue <| by
      simpa only [← Nat.cast_mul, heq] using h2.mul (h.smaller (u / 2) (by omega))
  · have heq : 2 * ((u + 1) / 2) = u + 1 := by omega
    simpa only [← Nat.cast_mul, heq] using h2.mul (h.smaller ((u + 1) / 2) (by omega))

theorem First.gap (h : First p u) (hp : p % 4 = 3) (p7 : 7 < p) :
    (u - 1) * u + 1 < p := by
  have u2 := h.two_le
  have up : u < p := by
    by_contra hu
    have h₁ := h.smaller (p - 1) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self, zero_sub] at h₁
    exact not_neg_one hp h₁
  have hp₁ := Nat.div_add_mod (p - 1) (u - 1)
  have hr := Nat.mod_lt (p - 1) (show 0 < u - 1 by omega)
  have hq : u ≤ (p - 1) / (u - 1) := by
    by_contra hq
    have h₁ := (h.smaller (u - 1) (by omega)).mul
      (h.smaller ((p - 1) / (u - 1)) (by omega))
    rw [← Nat.cast_mul] at h₁
    exact sum_forbidden hp h₁ (h.smaller ((p - 1) % (u - 1) + 1) (by omega))
          (by omega) (by omega) (by omega)

  have hq₁ := Nat.mul_le_mul_left (u - 1) hq
  by_contra hle
  have heq : (u - 1) * u + 1 = p := by omega
  have h4 : 4 ≤ u := by
    by_contra hu
    have hm := Nat.mul_le_mul (show u - 1 ≤ 2 by omega) (show u ≤ 3 by omega)
    omega
  have h₁ := (h.next_square h4).mul (h.smaller (u - 2) (by omega))
  rw [← Nat.cast_mul] at h₁
  apply sum_forbidden hp h₁ (h.smaller 3 (by omega)) (by omega) (by omega)
  rw [← heq]
  have ht : u = (u - 2) + 2 := by omega
  have ht' : u - 1 = (u - 2) + 1 := by omega
  nlinarith

def Top (n : ℕ) (t : ZMod p) : ZMod p :=
  n + (n : ZMod p)^2 * t^2

def Feasible (p n : ℕ) : Prop :=
  ∃ t : ZMod p, (1 - (n : ZMod p)) * t^2 = 1

theorem First.witness (h : First p u) (hp : p % 4 = 3) :
    Feasible p (u + 1) := by
  have u0 : (u : ZMod p) ≠ 0 := by
    intro e
    exact h.nonresidue ⟨0, by simp [e]⟩
  have hs : IsSquare (-(u : ZMod p)) := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr u0)).mp
    rw [← neg_one_mul, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr (not_neg_one hp),
      quadraticChar_neg_one_iff_not_isSquare.mpr h.nonresidue]
    norm_num
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp hs.inv
  refine ⟨t, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, ← ht, show
    (1 : ZMod p) - (u + 1) = -(u : ZMod p) by ring,
    mul_inv_cancel₀ (neg_ne_zero.mpr u0)]

theorem First.shortest (h : First p u) (hp : p % 4 = 3) {n : ℕ}
    (hn : 2 ≤ n) (hf : Feasible p n) : u + 1 ≤ n := by
  obtain ⟨t, ht⟩ := hf
  by_contra hlt
  have hs := (h.smaller (n-1) (by omega)).mul
    ((isSquare_iff_exists_sq (t^2)).mpr ⟨t,rfl⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hs
  have hneg : ((n : ZMod p) - 1) * t^2 = -1 := by
    rw [← neg_sub (1 : ZMod p), neg_mul, ht]
  rw [hneg] at hs
  exact not_neg_one hp hs

theorem upper_identity {t : ZMod p} (ht : (1 - ((u + 1 : ℕ) : ZMod p)) * t^2 = 1) :
    (u : ZMod p) * (Top (u + 1) t + 1) + 1 = 0 := by
  unfold Top
  push_cast at ht ⊢
  calc
    _ = ((u : ZMod p) + 1)^2 * (1 - (1 - (u + 1)) * t^2) := by ring
    _ = 0 := by rw [ht]; ring

theorem First.above (h : First p u) (hp : p % 4 = 3) (p7 : 7 < p)
    {t : ZMod p} (ht : (1 - ((u + 1 : ℕ) : ZMod p)) * t^2 = 1) :
    u ≤ (Top (u + 1) t).val := by
  let a := (Top (u + 1) t).val + 1
  have hz : ((u * a + 1 : ℕ) : ZMod p) = 0 := by
    dsimp [a]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact upper_identity ht
  by_contra hlt
  have hle : a ≤ u := by dsimp [a]; omega
  rcases hle.eq_or_lt with he | he
  · rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_eq_zero_iff_eq_neg] at hz
    exact not_neg_one hp ⟨u,hz.symm⟩
  · have hsmall := Nat.mul_le_mul_right u (show a ≤ u - 1 by omega)
    have hgap := h.gap hp p7
    rw [Nat.mul_comm] at hz
    exact of_small (by omega) (by omega) hz

theorem choose_nonzero {x : ZMod p} (hx : u ≤ x.val) :
    ¬ p ∣ x.val.choose u := by
  intro he
  have h1 : p ∣ x.val.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hx]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _
  exact (Nat.not_le_of_lt x.val_lt) <| (Fact.out : p.Prime).dvd_factorial.mp h1

/-- The first feasible length already gives a nonzero binomial coefficient. -/
theorem optimal (p7 : 7 < p) (hp : p % 4 = 3) :
    ∃ u, First p u ∧ 2 ≤ u + 1 ∧ u + 1 ≤ p ∧
      Feasible p (u + 1) ∧
      (∀ n, 2 ≤ n → Feasible p n → u + 1 ≤ n) ∧
      (∀ t : ZMod p, (1 - ((u + 1 : ℕ) : ZMod p)) * t^2 = 1 →
        ¬ p ∣ (Top (u + 1) t).val.choose u) := by
  obtain ⟨u,h⟩ := first_exists hp
  have hu := h.two_le
  have up : u + 1 ≤ p := by
    obtain ⟨t,ht⟩ := h.witness hp
    exact Nat.succ_le_of_lt <| lt_of_le_of_lt (h.above hp p7 ht) (Top (u + 1) t).val_lt
  exact ⟨u,h,by omega,up,h.witness hp,
    fun _ hn hf => h.shortest hp hn hf,
    fun _ ht => choose_nonzero (h.above hp p7 ht)⟩

end OnePoint
