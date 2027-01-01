import CaExpand

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

theorem minor_apply (s : Finset ι) (w : V) (t : ℕ) (L : A →ₗ[K] K)
    (x l : List V) (f : List V → K)
    (hx : ∀ y, y.length + 1 = x.length + l.length →
        L (points D s ^ t * letters D s y) = f y) :
    L (points D s ^ t * minor D.pair w (letters D s) x l) =
        minor D.pair w f x l := by
  induction l generalizing x with
  | nil => simp [minor]
  | cons v l ih =>
    simp only [minor,mul_sub,map_sub,mul_smul_comm,map_smul]
    rw [hx _ (by simp [Nat.add_assoc]),ih]
    intro y hy
    apply hx
    simp at hy ⊢
    omega

def Reads (s : Finset ι) (L : A →ₗ[K] K) : Prop :=
  ∀ (w : V) (x y : A), L (x * (total D s w * y)) = 0

theorem measure_step (s : Finset ι) (w : V) (t : ℕ) (L : A →ₗ[K] K)
    (h : Reads D s L) (l : List V) :
    L (points D s ^ t * letters D s (w::l)) =
     -L (points D s ^ (t+1) * minor D.pair w (letters D s) [] l) := by
  have e := h w (points D s ^ t) (letters D s l)
  rw [collision,mul_add,map_add,← mul_assoc (points D s ^ t) (points D s),
    ← pow_succ] at e
  exact eq_neg_of_add_eq_zero_left e

end CanonicalRows
