import ChargeLaw

/-! The four-label identity is only required away from its degenerate cases.
At the missing arguments symmetry and the duality relation suffice. -/
namespace Charge
variable {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]

structure Triangle (A Y : Type*) [AddCommGroup A] [AddCommGroup Y] where
  v : A → A → Y
  null : ∀ a, v a 0 = 0
  symm : ∀ a b, v a b = v b a
  dual : ∀ a b, v (-a) (-b) = -v a b
  rotate : ∀ a b, v a b = v b (-(a+b))
  assoc : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → a+b ≠ 0 →
    b+c ≠ 0 → a+b+c ≠ 0 → v a b + v (a+b) c = v b c + v a (b+c)

variable (J : Triangle A Y)

theorem left_null (a : A) : J.v 0 a = 0 := (J.symm _ _).trans (J.null a)

theorem opposite (a : A) : J.v a (-a) = 0 := by
  rw [J.rotate, add_neg_cancel, neg_zero, J.null]

theorem gap (a b : A) : J.v a (-a+b) = -J.v (-a) b := by
  rw [← J.dual, neg_neg, J.symm a (-b), J.rotate (-b) a,
      show -(-b+a) = -a+b by abel]

theorem four_labels (a b c : A) :
    J.v a b + J.v (a+b) c = J.v b c + J.v a (b+c) := by
  by_cases ha : a = 0
  · rw [ha, zero_add, left_null, left_null, zero_add, add_zero]
  by_cases hb : b = 0
  · rw [hb, add_zero, zero_add, J.null, left_null]
  by_cases hc : c = 0
  · rw [hc, add_zero, J.null, J.null, zero_add, add_zero]
  by_cases hab : a+b = 0
  · rw [show b = -a by rw [← add_eq_zero_iff_eq_neg']; exact hab,
      add_neg_cancel, opposite, left_null, gap, add_neg_cancel, add_zero]
  by_cases hbc : b+c = 0
  · have he : c = -b := by rw [← add_eq_zero_iff_eq_neg']; exact hbc
    rw [he, add_neg_cancel, J.null, opposite, J.symm (a+b) (-b),
       show a+b = -(-b)+a by rw [neg_neg, add_comm], gap, neg_neg, J.symm b a,
       add_neg_cancel, add_zero]
  by_cases hall : a+b+c = 0
  · have he : c = -(a+b) := by rw [← add_eq_zero_iff_eq_neg']; exact hall
    rw [he, opposite, show b + -(a+b) = -a by abel, opposite, J.rotate a b]
  exact J.assoc a b c ha hb hc hab hbc hall

def law : Law A Y := ⟨J.v, J.null, J.symm, four_labels J⟩

theorem signed (a : A) : token (law J) (-a) = -token (law J) a := by
  rw [reverse]
  change put (law J) (J.v a (-a)) - _ = _
  rw [opposite, map_zero, zero_sub]

theorem triple (a b : A) :
    put (law J) (J.v a b) =
       token (law J) a + token (law J) b + token (law J) (-(a+b)) := by
  have h := encode (law J) a b
  change put (law J) (J.v a b + J.v (a+b) (-(a+b))) = _ at h
  rwa [opposite, add_zero] at h

end Charge
