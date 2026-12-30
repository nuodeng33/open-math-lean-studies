import SlotPlanAngles

namespace SlotPlan

def Weights : List Row → ℤ → ℤ → Prop
  | [], _, e => e = 0
  | r :: rs, s, e => ∃ z : ℤ, Slice r s z ∧ Weights rs s (e-z)

def Seen (rs : List Row) (a n : ℤ) : Prop :=
   ∃ s, Sign s ∧ Weights rs s (n - s*a)

theorem combine (f : Row → ℤ) (s : ℤ)
    (h : ∀ r, Slice r s (r.u+r.v+f r) ∧ ∀ z, Slice r s z → z ≤ r.u+r.v+f r)
    (rs : List Row) :
    Weights rs s (width rs + tot f rs) ∧
    ∀ e, Weights rs s e → e ≤ width rs + tot f rs := by
  unfold width
  induction rs with
  | nil => exact ⟨rfl,fun e g => by simp only [Weights] at g; simp [tot,g]⟩
  | cons r rs ih =>
    simp only [tot]
    constructor
    · refine ⟨_,(h r).1,?_⟩
      convert ih.1 using 1
      omega
    · rintro e ⟨z,w,g⟩
      have j := ih.2 _ g
      have b := (h r).2 _ w
      omega

theorem peak (rs : List Row) (a : ℤ) :
    Seen rs a (level rs a) ∧ ∀ n, Seen rs a n → n ≤ level rs a := by
  have p := combine front 1 positive_max rs
  have q := combine back (-1) negative_max rs
  unfold level endpoint
  constructor
  · by_cases g : -a+tot back rs ≤ a+tot front rs
    · refine ⟨1,Or.inl rfl,?_⟩
      rw [show width rs + max (a+tot front rs) (-a+tot back rs) - 1*a =
        width rs + tot front rs by simp only [Int.one_mul]; omega]
      exact p.1
    · refine ⟨-1,Or.inr rfl,?_⟩
      rw [show width rs + max (a+tot front rs) (-a+tot back rs) - -1*a =
        width rs + tot back rs by simp only [Int.neg_mul,Int.one_mul]; omega]
      exact q.1
  · rintro n ⟨s,h,w⟩
    rcases h with rfl | rfl
    · have b := p.2 _ w
      simp only [Int.one_mul] at b
      omega
    · have b := q.2 _ w
      simp only [Int.neg_mul,Int.one_mul] at b
      omega

end SlotPlan
