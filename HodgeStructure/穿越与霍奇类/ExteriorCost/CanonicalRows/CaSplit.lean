import CaFormula

namespace CanonicalRows

variable {V W K : Type} [Field K]

theorem minor_zero (b : V → V → K) (w : V) (f : List V → K) (x y : List V)
    (h : ∀ v ∈ y, b w v = 0) :
    minor b w f x y = 0 := by
  induction y generalizing x with
  | nil => rfl
  | cons v y ih =>
    rw [minor,h v (by simp),zero_smul,ih,sub_zero]
    exact fun z hz => h z (by simp [hz])

theorem minor_split (b : V → V → K) (w : V) (f g : List V → K)
    (x l y : List V) (c : K) (h : ∀ v ∈ y, b w v = 0)
    (step : ∀ z : List V, z.length + 1 = x.length + l.length →
      z ⊆ x ++ l → f (z ++ y) = g z * c) :
    minor b w f x (l ++ y) = minor b w g x l * c := by
  induction l generalizing x with
  | nil => rw [List.nil_append,minor_zero b w f x y h,minor,zero_mul]
  | cons v l ih =>
    have inc : x ++ l ⊆ x ++ (v :: l) := by
      intro a ha
      simp at ha ⊢
      exact ha.imp_right Or.inr

    rw [List.cons_append,minor,minor,← List.append_assoc,
        step _ (by simp [Nat.add_assoc]) inc,ih,sub_mul,smul_eq_mul,smul_eq_mul,mul_assoc]
    intro z hz hz'
    apply step
    · simp at hz ⊢
      omega
    · simpa only [List.append_assoc,List.singleton_append] using hz'

theorem pf_split (b : V → V → K) (n m : ℕ) (x y : List V)
    (len : x.length = 2*n) (h : ∀ w ∈ x, ∀ v ∈ y, b w v = 0) :
    pf b (n+m) (x ++ y) = pf b n x * pf b m y := by
  induction n generalizing x with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using len)
    rw [List.nil_append,zero_add,pf,one_mul]
  | succ n ih =>
    obtain _|⟨w,x⟩ := x
    · simp at len
    rw [List.cons_append,Nat.succ_add,pf,pf]
    apply minor_split _ _ _ _ _ _ _ _ (h w (by simp))
    intro z hz hz'
    apply ih
    · simp at len hz
      omega
    · intro u hu
      have us : u ∈ x := by simpa using hz' hu
      exact h u (by simp [us])

end CanonicalRows
