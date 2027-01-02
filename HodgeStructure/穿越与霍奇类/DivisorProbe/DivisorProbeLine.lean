import DivisorProbePoint

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {I A : Type*} [AddCommGroup A]

inductive Walk (E : I → I → A → Prop) : I → I → A → Prop where
  | stop (i) : Walk E i i 0
  | link {i j a} : E i j a → Walk E i j a
  | flip {i j a} : Walk E i j a → Walk E j i (-a)
  | pair {i j k a b} : Walk E i j a → Walk E j k b → Walk E i k (a+b)

variable {E : I → I → A → Prop}

theorem telescopes {f : I → A} (hf : ∀ i j a, E i j a → f i - f j = a)
    {i j a} (h : Walk E i j a) : f i - f j = a := by
  induction h with
  | stop i => exact sub_self _
  | link g => exact hf _ _ _ g
  | flip _ ih => rw [← ih, neg_sub]
  | pair _ _ ih ik => rw [← ih, ← ik]; abel

end DivisorProbe
