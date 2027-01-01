import ResidueFrameKernel

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {N f g b c : Op V}
    {D E : Op (Ser V)} {e : ℕ}

theorem eval_surj (h : Killed N e) : Function.Surjective (subst N e) :=
  fun v => ⟨unitAt v,constant_value h v⟩

theorem eval_kernel (h : Killed N e) (x : Ser V) (hx : subst N e x=0) :
    ∃ y, x=linearStep N y := by
  use quotientTail N e x
  have a := division h x
  have b : unitAt (0:V)=0 := by ext i; cases i <;> rfl
  rwa [hx,b,zero_add] at a

theorem specialize (h : Killed N e) (hd : compatible N e D f b)
    (he : compatible N e E g c) (h₁ : boundary D E) (h₂ : boundary E D)
    (u : follow f g) (v : follow g f) : follow b c := by
  apply exact_quotient (D:=D) (E:=E) (p:=subst N e) (linearStep N) (step_null h)
    hd.comm he.comm (eval_kernel h) (eval_zero h) (eval_surj h)
    hd.value he.value _ _ h₂
  · exact exact_series hd.head he.head u h₁
  · exact exact_series he.head hd.head v h₂

def word (f N : Op V) (l : List (Op V)) :=
  (l.map (fun b => f-N*b)).prod

def formalWord (f : Op V) (l : List (Op V)) :=
  (l.map (fun b => act f-s*act b)).prod

theorem both_orders (h : Killed N e) (hf : ∀ x, N (f x)=f (N x))
    (l r : List (Op V)) (hl : ∀ b ∈ l, ∀ x, N (b x)=b (N x))
    (hr : ∀ b ∈ r, ∀ x, N (b x)=b (N x))
    (h₁ : boundary (formalWord f l) (formalWord f r))
    (h₂ : boundary (formalWord f r) (formalWord f l))
    (u : follow (f^l.length) (f^r.length)) (v : follow (f^r.length) (f^l.length)) :
    follow (word f N l) (word f N r) ∧ follow (word f N r) (word f N l) := by
  have a := comp_twists h hf l hl
  have b := comp_twists h hf r hr
  exact ⟨specialize h a b h₁ h₂ u v,specialize h b a h₂ h₁ v u⟩

end ResidueFrame
