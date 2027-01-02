import BoxGen
import BoxInv

namespace KSBox

variable {S : ℤ → Prop}

theorem extract (T : Transfer S) (b : ℕ) (M : T.D b) (n : ℤ)
    (h : ∀ g : Word b, g ≠ zero b → T.L b M g = 0)
    (ht : T.L b M (zero b) = ((2^(b+1) * n : ℤ) : ℚ)) :
    ∃ v : Word b → ℤ, (∀ p, S (v p)) ∧ (∀ p, v p = 2*n) ∧ S (2*n) := by
  obtain ⟨v,hv,e⟩ := realize T b M
  have van : Vanish b v := by
    intro g hg
    have t := h g hg
    rw [e] at t
    exact_mod_cast t
  rw [e] at ht
  have z := primitive b v van n (by exact_mod_cast ht)
  exact ⟨v,hv,z, (z (zero b)) ▸ hv (zero b)⟩

/-- At each nontrivial fixed locus the value comes from a class fixed
    by a reflection reversing the primitive generator. -/
def Reflects (q : ℚ) : Prop :=
  ∃ (A : Type) (read : A → ℚ) (r : A → A) (x : A), read x = q ∧
    (∀ a, read (r a) = -read a) ∧ r x = x

theorem anti {q : ℚ} (h : Reflects q) : q = 0 := by
  obtain ⟨_,f,r,x,hx,e,rx⟩ := h
  have w := e x
  rw [rx,hx] at w
  have hq : (2 : ℚ) * q = 0 := by rw [two_mul,← sub_neg_eq_add,← w,sub_self]
  exact (mul_eq_zero.mp hq).resolve_left (by decide)

theorem constant_sum (b : ℕ) (n : ℤ) :
    total b (fun _ => n) = 2^b * n := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [total,ih,pow_succ]; ring

theorem charge (T : Transfer S) (b : ℕ) (M : T.D b) (n : ℤ)
    (h : ∀ g : Word b, g ≠ zero b → Reflects (T.L b M g))
    (ht : T.L b M (zero b) = (total (b+1) (fun _ => n) : ℚ)) : S (2*n) := by
  rw [constant_sum] at ht
  obtain ⟨_,_,_,k⟩ := extract T b M n (fun g hg => anti (h g hg)) ht
  exact k

end KSBox