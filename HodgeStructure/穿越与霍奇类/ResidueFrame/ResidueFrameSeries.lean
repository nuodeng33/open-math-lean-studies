import ResidueFrameSnake

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V]

abbrev Op (V : Type*) [AddCommGroup V] := AddMonoid.End V

def act (f : Op V) : Op (Ser V) where
  toFun := fun x i => f (x i)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

def s : Op (Ser V) where
  toFun := shift
  map_zero' := by ext i; cases i <;> rfl
  map_add' := by intro x y; ext i; cases i <;> simp [shift]

structure compatible (N : Op V) (e : ℕ) (D : Op (Ser V)) (f d : Op V) : Prop where
  head : onFront f D
  comm : ∀ x, linearStep N (D x) = D (linearStep N x)
  value : ∀ x, subst N e (D x) = d (subst N e x)

variable {N b c d f : Op V} {e : ℕ} {D E : Op (Ser V)}

theorem comp_mul (h : compatible N e D b c) (g : compatible N e E d f) :
    compatible N e (D*E) (b*d) (c*f) := by
  constructor
  · constructor
    · intro x
      exact (congrArg D (g.head.1 x)).trans (h.head.1 (E x))
    · intro x
      exact (h.head.2 (E x)).trans (congrArg b (g.head.2 x))
  · exact fun x => (h.comm (E x)).trans (congrArg D (g.comm x))
  · exact fun x => (h.value (E x)).trans (congrArg c (g.value x))

theorem comp_id (N : Op V) (e : ℕ) : compatible N e 1 1 1 :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem comp_pow (h : compatible N e D b c) (i : ℕ) :
    compatible N e (D^i) (b^i) (c^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact comp_id _ _
  | succ i ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact comp_mul ih h

theorem step_sub (N : V →+ V) (x y : Ser V) :
    linearStep N (x-y)=linearStep N x-linearStep N y := by
  ext i
  simp only [linearStep,shift_sub,Pi.sub_apply,map_sub]
  abel

theorem comp_sub (h : compatible N e D b c) (g : compatible N e E d f) :
    compatible N e (D-E) (b-d) (c-f) := by
  constructor
  · constructor
    · intro x
      change D (shift x)-E (shift x)=shift (D x-E x)
      exact (congrArg₂ (·-·) (h.head.1 x) (g.head.1 x)).trans (shift_sub _ _).symm
    · intro x
      change D x 0-E x 0=b (x 0)-d (x 0)
      exact congrArg₂ (·-·) (h.head.2 x) (g.head.2 x)
  · intro x
    change linearStep N (D x-E x)=D (linearStep N x)-E (linearStep N x)
    rw [← h.comm,← g.comm]
    exact step_sub _ _ _
  · intro x
    change subst N e (D x-E x)=c (subst N e x)-f (subst N e x)
    rw [map_sub,h.value,g.value]

end ResidueFrame
