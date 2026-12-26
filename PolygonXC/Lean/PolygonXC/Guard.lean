module

public import PolygonXC.Frame

/-! Slack estimates from intervals adjacent to a retained block. All monotonicity
    assumptions below refer to the five intervals inside a single group. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC.Frame

variable {I K : Type} [LinearOrder I] [LinearOrder K] (q : Frame I K) (p : Axis I)

/-- A point in any earlier or current block precedes the two right intervals. -/
private theorem before_guard {i t : K} {a : I} {g : Fin 5}
    (hit : i ≤ t) (ha : q.Has i a) (hg : 2 < g) :
    a ≤ q.L t g := by
  apply ha.2.trans
  rcases hit.eq_or_lt with rfl | hit
  · exact (q.next _ _ _ hg).le
  · exact (q.apart _ _ hit _ _).le

private theorem after_guard {t j : K} {b : I} {g : Fin 5}
    (htj : t < j) (hb : q.Has j b) :
    q.R t g ≤ b :=
  (q.apart t j htj g 2).le.trans hb.1

private theorem earlier_column {a b c : I} (hac : a ≤ c) (hcb : c ≤ b) :
    p.d b c ≤ p.d b a := by
  rw [p.split b a c]
  exact (le_add_of_nonneg_right (p.nn c a)).trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (p.mx.monotone hcb)) (sub_nonneg.mpr (p.ms.monotone hac))))

/-- If both spans increase, the two intervals to the right of the retained
    centre give both directed slack estimates for any cut across group `t`. -/
private theorem growing_pair
    (hx : ∀ i, Monotone (q.span p.x i)) (hs : ∀ i, Monotone (q.span p.s i))
    {i t j : K} {a b : I} (hit : i ≤ t) (htj : t < j) (ha : q.Has i a) (hb : q.Has j b) :
    q.cap p t ≤ p.d b a ∧ q.cap p t ≤ p.d a b := by
  have h₁ : q.span p.x t 4 * q.span p.s t 3 ≤ p.d b a :=
    p.rise (q.before_guard hit ha (by decide : (2 : Fin 5) < 3)) (q.strict t 3).le
      (q.next t 3 4 (by decide)).le (q.strict t 4).le (q.after_guard htj hb)
  have h₂ : q.span p.x t 3 * q.span p.s t 4 ≤ p.d a b :=
    p.fall (q.before_guard hit ha (by decide : (2 : Fin 5) < 3)) (q.strict t 3).le
      (q.next t 3 4 (by decide)).le (q.strict t 4).le (q.after_guard htj hb)
  exact ⟨le_trans (mul_le_mul (hx t (by decide : (2 : Fin 5) ≤ 4))
      (hs t (by decide : (2 : Fin 5) ≤ 3)) (q.steep p t 2).le (q.wide p t 4).le) h₁,
    le_trans (mul_le_mul (hx t (by decide : (2 : Fin 5) ≤ 3))
      (hs t (by decide : (2 : Fin 5) ≤ 4)) (q.steep p t 2).le (q.wide p t 3).le) h₂⟩

private theorem growing_law
    (hx : ∀ i, Monotone (q.span p.x i)) (hs : ∀ i, Monotone (q.span p.s i)) :
    q.Law p (q.cap p) := by
  refine ⟨q.cap_pos p, ?_, ?_, ?_⟩
  · intro i t j hit htj a b ha hb
    exact mul_le_mul_of_nonneg_right (q.growing_pair p hx hs hit htj ha hb).1
      (q.cap_pos p i).le
  · intro l t k hlt htk a b ha hb
    exact mul_le_mul_of_nonneg_right (q.growing_pair p hx hs hlt htk hb ha).2
      (q.cap_pos p k).le
  · intro i j l t hit hlt htj a b c e ha hb hc he
    rcases le_total b c with hbc | hcb
    · have h₁ := (q.growing_pair p hx hs hit htj ha hb).1
      have h₂ := p.go_left (q.ordered he hb (hlt.trans_lt htj)).le hbc
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (p.nn _ _) (p.nn _ _))
        (q.cap_pos p i).le
    · have h₁ := earlier_column p (q.ordered ha hc (hit.trans_lt htj)).le hcb
      have h₂ := (q.growing_pair p hx hs hlt htj he hc).2
      calc
        _ = p.d b c * q.cap p t * q.cap p i := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul h₁ h₂ (q.cap_pos p t).le (p.nn _ _)) (q.cap_pos p i).le

/-- For opposed spans, use the rightmost width as price and the intervening
    slope change as its multiplier. The increasing area hypothesis is local. -/
private theorem cover_cap
    (hx : ∀ i, Monotone (q.span p.x i)) (hh : ∀ i, Monotone (q.area p i)) (i : K) :
    q.cap p i ≤ q.span p.x i 4 * q.span p.s i 3 :=
  (hh i (by decide : (2 : Fin 5) ≤ 3)).trans
    (mul_le_mul_of_nonneg_right (hx i (by decide : (3 : Fin 5) ≤ 4)) (q.steep p i 3).le)

private theorem right_gain {i t j : K} {a b : I}
    (hit : i ≤ t) (htj : t < j) (ha : q.Has i a) (hb : q.Has j b) :
    q.span p.x t 4 * q.span p.s i 3 ≤ p.d b a := by
  have hm : q.R i 3 ≤ q.L t 4 := by
    rcases hit.eq_or_lt with rfl | hit
    · exact (q.next _ 3 4 (by decide)).le
    · exact (q.apart _ _ hit 3 4).le
  exact p.rise (q.before_guard le_rfl ha (by decide : (2 : Fin 5) < 3))
    (q.strict i 3).le hm (q.strict t 4).le (q.after_guard htj hb)

private theorem left_gain (hs : ∀ i, Antitone (q.span p.s i))
    {l t k : K} {a b : I} (hlt : l ≤ t) (htk : t < k) (ha : q.Has k a) (hb : q.Has l b) :
    q.span p.x t 4 * q.span p.s k 2 ≤ p.d b a := by
  have h : q.span p.x t 4 * q.span p.s k 1 ≤ p.d b a :=
    p.fall (q.before_guard hlt hb (by decide : (2 : Fin 5) < 4)) (q.strict t 4).le
      (q.apart t k htk 4 1).le (q.strict k 1).le
      ((q.next k 1 2 (by decide)).le.trans ha.1)
  exact (mul_le_mul_of_nonneg_left (hs k (by decide : (1 : Fin 5) ≤ 2))
    (q.wide p t 4).le).trans h

private theorem priced_up
    (hx : ∀ i, Monotone (q.span p.x i)) (hh : ∀ i, Monotone (q.area p i))
    {i t j : K} {a b : I} (hit : i ≤ t) (htj : t < j) (ha : q.Has i a) (hb : q.Has j b) :
    q.span p.x t 4 * q.cap p i ≤ p.d b a * q.span p.x i 4 := by
  calc
    _ ≤ q.span p.x t 4 * (q.span p.x i 4 * q.span p.s i 3) :=
      mul_le_mul_of_nonneg_left (q.cover_cap p hx hh i) (q.wide p t 4).le
    _ = q.span p.x t 4 * q.span p.s i 3 * q.span p.x i 4 := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (q.right_gain p hit htj ha hb) (q.wide p i 4).le

/-- When the local column c lies to the left of b, pay only for the portion
    of the retained interval up to b. -/
private theorem partial_width {j : K} {b c : I}
    (hb : q.Has j b) (hc : q.Has j c) (hcb : c ≤ b) :
    p.d b c ≤ (p.x b - p.x (q.L j 2)) * q.span p.s j 2 := by
  have h := p.bound hb.1 le_rfl hc.1 hcb
  exact h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (p.ms.monotone hb.2) le_rfl)
    (sub_nonneg.mpr (p.mx.monotone hb.1)))

private theorem opposed_law
    (hx : ∀ i, Monotone (q.span p.x i)) (hs : ∀ i, Antitone (q.span p.s i))
    (hh : ∀ i, Monotone (q.area p i)) :
    q.Law p (fun i => q.span p.x i 4) := by
  refine ⟨fun i => q.wide p i 4, ?_, ?_, ?_⟩
  · intro i t j hit htj a b ha hb
    exact q.priced_up p hx hh hit htj ha hb
  · intro l t k hlt htk a b ha hb
    change q.span p.x t 4 * (q.span p.x k 2 * q.span p.s k 2) ≤
      p.d b a * q.span p.x k 4
    calc
      _ = q.span p.x t 4 * q.span p.s k 2 * q.span p.x k 2 := by ac_rfl
      _ ≤ _ := mul_le_mul (q.left_gain p hs hlt htk ha hb)
        (hx k (by decide : (2 : Fin 5) ≤ 4)) (q.wide p k 2).le (p.nn _ _)
  · intro i j l t hit hlt htj a b c e ha hb hc he
    rcases le_total b c with hbc | hcb
    · have h₁ := q.priced_up p hx hh hit htj ha hb
      have h₂ := p.go_left (q.ordered he hb (hlt.trans_lt htj)).le hbc
      rw [mul_right_comm (p.d b a)]
      exact mul_le_mul h₁ h₂ (p.nn _ _) (mul_nonneg (p.nn _ _) (q.wide p i 4).le)
    · have h₁ : (p.x b - p.x (q.L j 2)) * q.span p.s i 3 ≤ p.d b a :=
        p.rise (q.before_guard le_rfl ha (by decide : (2 : Fin 5) < 3)) (q.strict i 3).le
          (q.apart i j (hit.trans_lt htj) 3 2).le hb.1 le_rfl
      have h₂ := q.left_gain p hs hlt htj hc he
      have h₃ := mul_le_mul_of_nonneg_left (q.cover_cap p hx hh i) (q.wide p t 4).le
      have h₄ := q.partial_width p hb hc hcb
      calc
        _ ≤ q.span p.x t 4 * (q.span p.x i 4 * q.span p.s i 3) *
            ((p.x b - p.x (q.L j 2)) * q.span p.s j 2) :=
          mul_le_mul h₃ h₄ (p.nn _ _)
            (mul_nonneg (q.wide p t 4).le ((q.cap_pos p i).le.trans (q.cover_cap p hx hh i)))
        _ = ((p.x b - p.x (q.L j 2)) * q.span p.s i 3) *
            (q.span p.x t 4 * q.span p.s j 2) * q.span p.x i 4 := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul h₁ h₂ (mul_nonneg (q.wide p t 4).le (q.steep p j 2).le) (p.nn _ _))
          (q.wide p i 4).le

/-- The local width and area monotonicities suffice in either slope direction. -/
theorem guard_law
    (hx : ∀ i, Monotone (q.span p.x i)) (hs : SameDirection (q.span p.s))
    (hh : ∀ i, Monotone (q.area p i)) :
    ∃ W, q.Law p W := by
  rcases hs with hs | hs
  · exact ⟨_, q.growing_law p hx hs⟩
  · exact ⟨_, q.opposed_law p hx hs hh⟩

end PolygonXC.Frame
