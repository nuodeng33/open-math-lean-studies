import SpinCount

namespace SpinSource

variable {n d : ℕ}

def twoAxes (T : Table n d) (i j : Fin n) : Prop :=
  ∀ e, ∃ c : ℤ, ∀ x y : ℤ, (x=1 ∨ x= -1) → (y=1 ∨ y= -1) →
    let a := c + x * T.wt e i + y * T.wt e j
    a = 1 ∨ a = -1

theorem single (T : Table n d) {i j : Fin n} (h : twoAxes T i j) :
    ∀ e k, T.wt e k = 0 := by
  intro e k
  by_contra hk
  have hi := occupied T hk i
  have hj := occupied T hk j
  obtain ⟨c,s⟩ := h e
  have pp := s 1 1 (Or.inl rfl) (Or.inl rfl)
  have pn := s 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have np := s (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have nn := s (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  simp only [one_mul,neg_one_mul] at pp pn np nn
  omega

theorem no_tensor {ι : Type*} [Fintype ι] {dim : ι → ℕ}
    (T : ∀ a, Table n (dim a)) (i j k : Fin n) (h : ∀ a, twoAxes (T a) i j)
    (e : ∀ a, Fin (dim a)) : (∑ a, (T a).wt (e a) k) = 0 := by
  exact Finset.sum_eq_zero (fun a _ => single (T a) (h a) (e a) k)

end SpinSource
