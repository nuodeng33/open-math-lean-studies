namespace MarkedTwist
variable {R : Type} [Lean.Grind.Field R] {ι : Type}

def row (a x : ι → R) (i j : ι) : R := a j*x i-a i*x j

theorem effective (a x : ι → R) (i : ι) (hi : a i ≠ 0)
    (h : ∀ j, j ≠ i → row a x i j = 0) :
    ∃ s:R, ∀ j, x j = s*a j := by
  refine ⟨x i*(a i)⁻¹,?_⟩
  intro j
  have inv := Lean.Grind.Field.mul_inv_cancel hi
  by_cases e : j=i
  · subst j
    grind
  have H := h j e
  unfold row at H
  grind

def edge [DecidableEq ι] (i j : ι) (s : ι) : R :=
  (if s=i then 1 else 0) - (if s=j then 1 else 0)

theorem connect [DecidableEq ι] (a : ι → R) (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : a j ≠ 0) :
    row a (edge i k) i j ≠ 0 := by
  unfold row edge
  grind

theorem independent [DecidableEq ι] (a : ι → R) (i j k l : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (hl : a l ≠ 0)
    (x y z : R) (h : ∀ t, x*edge i j t + y*edge i k t = z*a t) :
    x=0 ∧ y=0 ∧ z=0 := by
  have A := h j
  have B := h k
  have C := h l
  clear h
  unfold edge at *
  grind

end MarkedTwist
