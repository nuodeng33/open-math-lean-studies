/-! Finite transport controls conjugation at arbitrary depth. -/
namespace ArcPrym

variable {X Y A B : Type}

def travel (forward backward twist : X → X) (x : X) := forward (twist (backward x))

theorem fixes_all (forward backward twist : X → X)
    (h : ∀ x, twist x=x) (k : ∀ x, forward (backward x)=x) :
    ∀ x, travel forward backward twist x=x := by
  intro x
  unfold travel
  rw [h,k]

theorem lift_return (pi : A → B) (f g t : A → A) (u v w : B → B)
    (hf : ∀ x, pi (f x)=u (pi x)) (hg : ∀ x, pi (g x)=v (pi x))
    (ht : ∀ x, pi (t x)=w (pi x)) :
    ∀ x, pi (travel f g t x)=travel u v w (pi x) := by
  intro x
  unfold travel
  rw [hf,ht,hg]

theorem two_levels
    (alpha beta inertia : X → X)
    (ha : ∀ x, inertia x=x) (hb : ∀ x, alpha (beta x)=x)
    (pi : A → B) (f g t : A → A) (u v w : B → B)
    (hf : ∀ x, pi (f x)=u (pi x)) (hg : ∀ x, pi (g x)=v (pi x))
    (ht : ∀ x, pi (t x)=w (pi x)) :
    (∀ x, travel alpha beta inertia x=x) ∧
    (∀ x, pi (travel f g t x)=travel u v w (pi x)) :=
  ⟨fixes_all alpha beta inertia ha hb, lift_return pi f g t u v w hf hg ht⟩

end ArcPrym
