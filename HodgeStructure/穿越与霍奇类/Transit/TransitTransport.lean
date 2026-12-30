import TransitCriterion

namespace Transit

universe u

structure Space where
  base : Type u
  q : base → ℤ
  b : base → base → ℤ

def available (s : Space) : Prop :=
  ∃ x y : s.base, s.q x=0 ∧ s.q y=0 ∧ s.b x y=1

def keeps (a b : Space) : Prop :=
  ∃ f : b.base → a.base,
    (∀ x, a.q (f x)=b.q x) ∧ ∀ x y, a.b (f x) (f y)=b.b x y

inductive Chain : Space.{u} → Space.{u} → Prop
  | nil (a) : Chain a a
  | cons {a b c} : keeps a b → Chain b c → Chain a c

theorem back {a b : Space} (h : keeps a b) (w : available b) :
    available a := by
  obtain ⟨f,hq,hb⟩ := h
  obtain ⟨x,y,g,d,e⟩ := w
  exact ⟨f x,f y,(hq _).trans g,(hq _).trans d,(hb _ _).trans e⟩

theorem pull {a b : Space.{u}} (h : Chain a b) (w : available b) :
    available a := by
  induction h with
  | nil => exact w
  | cons f _ ih => exact back f (ih w)

end Transit
