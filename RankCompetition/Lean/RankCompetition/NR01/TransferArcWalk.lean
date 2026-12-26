module

public import RankCompetition.NR01.TransferArcRatio

/-! A path increasing through sites in a half circle cannot
bypass another saturated edge of the same nonnegative product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

variable {n : ℕ}

def angle (n x y : ℕ) := ((y:ℝ) - x)*theta n

def strength (n x y : ℕ) := gain n (angle n x y)

structure Band (n : ℕ) (E : ℕ → ℕ → Prop) (w : ℕ → ℝ) : Prop where
  order : 3 ≤ n
  long : ∀ x y, E x y → x+3 ≤ y
  positive : ∀ x y, E x y → 0 < w x*w y
  transfer : ∀ x y, E x y → ratio n (w x*w y) (strength n x y)

inductive OddWalk (E : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | one {x y} (h : E x y) : OddWalk E x y
  | step {x a b y} (h : E x a) (g : E a b) (t : OddWalk E b y) : OddWalk E x y

variable {E : ℕ → ℕ → Prop} {w : ℕ → ℝ} {x a b y : ℕ}

lemma OddWalk.long (h : OddWalk E x y) (m : Band n E w) : x + 3 ≤ y := by
  induction h with
  | one h => exact m.long _ _ h
  | step h g _ ih =>
    have h₁ := m.long _ _ h
    have h₂ := m.long _ _ g
    omega

lemma angle_min (hn : 3 ≤ n) {x y} (h : x+3 ≤ y) : 3*theta n ≤ angle n x y := by
  have ht : (x:ℝ)+3 ≤ (y:ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (by linarith) (positive_step (by omega : 0 < n)).le

lemma angle_max (hn : 3 ≤ n) {x y} (h : y ≤ x+n) : angle n x y ≤ π := by
  have ht : (y:ℝ) ≤ (x:ℝ)+n := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right (show (y:ℝ)-x ≤ n by linarith)
    (positive_step (by omega : 0 < n)).le).trans_eq (full_turn (by omega))

lemma three_piece {p q r : ℝ} (hn : 3 ≤ n)
    (hp : 3*theta n ≤ p) (hq : 3*theta n ≤ q) (hr : 3*theta n ≤ r)
    (he : p + q + r ≤ π) :
    gain n (p+q+r) * gain n q < gain n p * gain n r := by
  let f := fun _ : Bool => q
  let g := fun t : Bool => if t then p else r
  have h : ∀ t ∈ ({true,false} : Finset Bool), 3*theta n ≤ g t := by
    intro t _
    cases t <;> assumption
  have hh := closing hn ({true} : Finset Bool) {true,false} f g
    (by simp) (by decide) (fun _ _ => hq) h (by simp [f,g];ring) he
  simpa [f,g] using hh

lemma Band.extend (m : Band n E w) (hx : E x a) (ha : E a b)
    (hb : b+3 ≤ y) (hy : y ≤ x+n)
    {t : ℝ} (ht : strength n b y ≤ t) (hr : ratio n (w b*w y) t) :
    ∃ v, strength n x y < v ∧ ratio n (w x*w y) v := by
  have h₁ := angle_min m.order (m.long _ _ hx)
  have h₂ := angle_min m.order (m.long _ _ ha)
  have h₃ := angle_min m.order hb
  have he : angle n x y = angle n x a + angle n a b + angle n b y := by
    unfold angle
    ring
  have h₄ := angle_max m.order hy
  rw [he] at h₄
  have hθ := positive_step (n := n) (by have := m.order;omega)
  have hp {z : ℝ} (hz : 3*theta n ≤ z) (hu : z + theta n < π) : 0 < gain n z := by
    obtain ⟨hs,ht⟩ := gain_lower m.order (by linarith : theta n ≤ z) hu
    exact hs.trans_le ht
  have h₅ := hp h₂ (by linarith)
  refine ⟨strength n x a * t / strength n a b, ?_,
    ratio.next m.order (m.transfer _ _ hx) (m.transfer _ _ ha) hr (m.positive _ _ ha) h₅⟩
  apply (lt_div_iff₀ h₅).mpr
  rw [strength,he]
  exact (three_piece m.order h₁ h₂ h₃ h₄).trans_le
    (mul_le_mul_of_nonneg_left ht (hp h₁ (by linarith)).le)

lemma OddWalk.bound (h : OddWalk E x y) (m : Band n E w) (hy : y ≤ x+n) :
    ∃ v, strength n x y ≤ v ∧ ratio n (w x*w y) v := by
  induction h with
  | one h => exact ⟨_,le_rfl,m.transfer _ _ h⟩
  | step h g t ih =>
    have h₁ := m.long _ _ h
    have h₂ := m.long _ _ g
    obtain ⟨_,ht,hr⟩ := ih (by omega)
    obtain ⟨v,hv,he⟩ := m.extend h g (t.long m) hy ht hr
    exact ⟨v,hv.le,he⟩

theorem Band.no_bypass (m : Band n E w) (ho : Odd n)
    (hy : y ≤ x+n) (h : E x y) (hx : E x a) (ha : E a b) (ht : OddWalk E b y) : False := by
  have h₁ := m.long _ _ hx
  have h₂ := m.long _ _ ha
  obtain ⟨_,hl,hr⟩ := ht.bound m (by omega)
  obtain ⟨_,hv,he⟩ := m.extend hx ha (ht.long m) hy hl hr
  exact hv.ne (ratio.eq ho m.order (m.positive _ _ h).ne' (m.transfer _ _ h) he)

end RankCompetition.NR01.Transfer.Arc
