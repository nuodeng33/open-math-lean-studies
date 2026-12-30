import RidgeDiff
import RidgeQuad

namespace Ridge
variable {V : Type*}
noncomputable section

structure Data (Q : Quad V) (n N r D : ℕ) where
  f : V → ℚ → ℚ
  g : V → ℚ → ℚ
  u : V → ℕ → ℚ
  hD : D ≠ 0
  read (x : V) : integralOn (f x) n
  err (x : V) : integralOn (g x) n
  key (x : V) :
    ((D:ℚ)*N) • f x =
      top n ((D:ℚ)*r*(Q.l x : ℚ)^n) + low n (u x) + (Q.q x : ℚ) • g x

variable {n N r D : ℕ} {Q : Quad V}

theorem relation (C : Data Q n N r D) (x : V) :
    ∃ a b : ℤ, (D:ℤ)*N*a = (D:ℤ)*r*Q.l x^n + Q.q x * b := by
  obtain ⟨a,ha⟩ := span n _ (C.read x)
  obtain ⟨b,hb⟩ := span n _ (C.err x)
  have t := project n (C.key x)
  rw [ha,hb] at t
  refine ⟨a,b,?_⟩
  exact_mod_cast t

end
end Ridge
