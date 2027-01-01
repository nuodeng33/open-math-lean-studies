import CaSplit

namespace CanonicalRows

variable {V W K : Type} [Field K]

theorem minor_scale (b : V → V → K) (a : W → W → K) (F : V → W) (e c : K)
    (h : ∀ x y, a (F x) (F y) = e * b x y) (w : V) (f : List W → K) (g : List V → K)
    (x l : List V) (step : ∀ z : List V, z.length + 1 = x.length + l.length →
      f (z.map F) = c * g z) :
    minor a (F w) f (x.map F) (l.map F) = e*c * minor b w g x l := by
  induction l generalizing x with
  | nil => simp [minor]
  | cons v l ih =>
    have nxt := ih (x ++ [v]) (by
      intro z hz
      apply step
      simp at hz ⊢
      omega)
    simp only [List.map_append,List.map_cons,List.map_nil] at nxt
    rw [List.map_cons, minor,minor,← List.map_append,
      step _ (by simp [Nat.add_assoc]),h,nxt,smul_eq_mul,smul_eq_mul]
    ring

theorem pf_scale (b : V → V → K) (a : W → W → K) (F : V → W) (e : K)
    (h : ∀ x y, a (F x) (F y) = e * b x y) (n : ℕ) (l : List V) (m : l.length = 2*n) :
    pf a n (l.map F) = e^n * pf b n l := by
  induction n generalizing l with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using m)
    rw [List.map_nil,pf,pf,pow_zero,one_mul]
  | succ n ih =>
    obtain _|⟨w,l⟩ := l
    · simp at m
    rw [List.map_cons,pf,pf,pow_succ']
    exact minor_scale b a F e _ h w _ _ [] l fun z hz =>
      ih z (by simp at m hz; omega)

end CanonicalRows
