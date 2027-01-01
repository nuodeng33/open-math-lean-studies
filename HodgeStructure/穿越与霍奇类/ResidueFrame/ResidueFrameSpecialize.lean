import ResidueFrameQuotient

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {N : Op V} {e m : ℕ}

theorem mul_zero_boundary {A B : Op V} (h : B*A=0) : boundary A B := by
  intro x
  exact congrArg (fun f : Op V => f x) h

structure regular (T : Op V) (m : ℕ) : Prop where
  exactPow : ∀ i j, i+j=m → follow (T^i) (T^j)

theorem substitution_test {T : Op V} (h : Killed N e) (ht : regular T m)
    (hc : ∀ x, N (T x)=T (N x)) (l r : List (Op V))
    (hlen : l.length+r.length=m)
    (hl : ∀ b ∈ l, ∀ x, N (b x)=b (N x))
    (hr : ∀ b ∈ r, ∀ x, N (b x)=b (N x))
    (ha : formalWord T r*formalWord T l=0)
    (hb : formalWord T l*formalWord T r=0) :
    follow (word T N l) (word T N r) ∧ follow (word T N r) (word T N l) := by
  exact both_orders h hc l r hl hr (mul_zero_boundary ha) (mul_zero_boundary hb)
    (ht.exactPow _ _ hlen) (ht.exactPow _ _ (by omega))

end ResidueFrame
