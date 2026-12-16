import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Finite colours ⇒ uniform drift. In contrast to the singular-value
    argument no projections, uniform angles or conditioning of tied sites
    are needed. Colour richness means that each observed colour occurs
    within the first and last ρ-fraction of the interval's elapsed clock. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Drift
open Finset
variable {J : Type*}

def Rich (ρ : ℝ) (t : ℕ → ℝ) (z : ℕ → J) (l r : ℕ) :=
  ∀ i, l ≤ i → i < r →
    (∃ j, l ≤ j ∧ j < r ∧ z j = z i ∧ t j - t l ≤ ρ*(t r - t l)) ∧
    (∃ j, l ≤ j ∧ j < r ∧ z j = z i ∧ t r - t j ≤ ρ*(t r - t l))

structure Regular (ρ δ B : ℝ) (t f : ℕ → ℝ) (z : ℕ → J) (m : ℝ) (l r : ℕ) : Prop where
  mono : Monotone t
  m0 : 0 ≤ m
  step : ∀ i, l ≤ i → i < r → t (i+1) - t i ≤ m
  rough : ∀ i j, l ≤ i → i ≤ j → j ≤ r → -B*(t j - t i) ≤ f j - f i
  gain : ∀ i j, l ≤ i → i ≤ j → j ≤ r → Rich ρ t z i j → δ*(t j - t i) ≤ f j - f i

variable {ρ δ B : ℝ} {t f : ℕ → ℝ} {z : ℕ → J} {m : ℝ} {l r : ℕ}

theorem Regular.sub (h : Regular ρ δ B t f z m l r) {a b : ℕ} (ha : l ≤ a) (hb : b ≤ r) :
    Regular ρ δ B t f z m a b :=
  ⟨h.mono,h.m0,fun i hi hj => h.step i (ha.trans hi) (hj.trans_le hb),
    fun i j hi hij hj => h.rough i j (ha.trans hi) hij (hj.trans hb),
    fun i j hi hij hj => h.gain i j (ha.trans hi) hij (hj.trans hb)⟩

theorem cutL (hρ : 0 < ρ) (h : Regular ρ δ B t f z m l r)
    (h0 : l ≤ r) {i : ℕ} (hl : l ≤ i) (hr : i < r)
    (hi : ¬∃ j, l ≤ j ∧ j < r ∧ z j = z i ∧ t j - t l ≤ ρ*(t r - t l)) :
    ∃ b, l < b ∧ b ≤ r ∧ ρ*(t r - t l)-m ≤ t b-t l ∧
      ∀ j, l ≤ j → j < b → z j ≠ z i := by
  have he : ∃ j, l ≤ j ∧ ρ*(t r - t l) < t j - t l := by
    exact ⟨i,hl,lt_of_not_ge fun hj => hi ⟨i,hl,hr,rfl,hj⟩⟩
  let b := Nat.find he
  have hb : l ≤ b ∧ ρ*(t r - t l) < t b-t l := Nat.find_spec he
  have hb' : b ≤ i := Nat.find_min' he ⟨hl,lt_of_not_ge fun hj => hi ⟨i,hl,hr,rfl,hj⟩⟩
  have hbl : l < b := by
    refine lt_of_le_of_ne hb.1 (fun e => ?_)
    have hx := hb.2
    rw [←e] at hx
    exact (mul_nonneg hρ.le (sub_nonneg.mpr (h.mono h0))).not_gt (by simpa using hx)
  refine ⟨b,hbl,hb'.trans hr.le,by linarith [h.m0,hb.2],?_⟩
  intro j h1 h2 h3
  exact hi ⟨j,h1,lt_trans (lt_of_lt_of_le h2 hb') hr,h3,
    le_of_not_gt fun hh => Nat.find_min he h2 ⟨h1,hh⟩⟩

theorem cutR (hρ : 0 < ρ) (h : Regular ρ δ B t f z m l r)
    {i : ℕ} (hl : l ≤ i) (hr : i < r)
    (hi : ¬∃ j, l ≤ j ∧ j < r ∧ z j = z i ∧ t r - t j ≤ ρ*(t r - t l))
    (hh : m < ρ*(t r - t l)) :
    ∃ b, l ≤ b ∧ b < r ∧ ρ*(t r - t l)-m ≤ t r-t b ∧
      ∀ j, b ≤ j → j < r → z j ≠ z i := by
  have he : ∃ j, l ≤ j ∧ t r-t j ≤ ρ*(t r - t l) := by
    exact ⟨r,hl.trans hr.le,by rw [sub_self];exact mul_nonneg hρ.le (sub_nonneg.mpr (h.mono (hl.trans hr.le)))⟩
  let b := Nat.find he
  have hb : l ≤ b ∧ t r-t b ≤ ρ*(t r - t l) := Nat.find_spec he
  have hb' : b ≤ r := Nat.find_min' he ⟨hl.trans hr.le,by rw [sub_self];linarith [h.m0]⟩
  have hbl : l < b := by
    by_contra! he'
    exact hi ⟨i,hl,hr,rfl,by linarith [h.mono (he'.trans hl),hb.2]⟩
  have hn : ρ*(t r-t l) < t r-t (b-1) := lt_of_not_ge fun hj =>
    Nat.find_min he (show b-1 < b by omega) ⟨by omega,hj⟩
  have hd := h.step (b-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hd
  have hbr : b < r := by
    refine lt_of_le_of_ne hb' (fun e => ?_)
    rw [e] at hd hn
    linarith
  refine ⟨b,hb.1,hbr,by linarith,?_⟩
  intro j h1 h2 h3
  exact hi ⟨j,hb.1.trans h1,h2,h3,by linarith [h.mono h1,hb.2]⟩

end MAIS.CoinLine.Parity.Drift
