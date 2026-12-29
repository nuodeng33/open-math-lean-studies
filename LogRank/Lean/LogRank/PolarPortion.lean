module

public import LogRank.PolarTypical

/-! Each restriction may choose both fractions and its own protocol. The only common lower bound is on the sum minus one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

def Portion (f : X → Y → Bool) (R : Finset X) (C : Finset Y) (x y : ℝ) (c : ℕ) :=
  ∃ (A : Finset X) (B : Finset Y),
    A ⊆ R ∧ B ⊆ C ∧ x * R.card ≤ A.card ∧ (1-y) * C.card ≤ B.card ∧
      Relay.Patch f A B c

def Advantage (f : X → Y → Bool) (R : Finset X) (C : Finset Y) (u : ℝ) (c : ℕ) :=
  ∃ x y : ℝ, x ≤ 1 ∧ 0 ≤ y ∧ u ≤ x-y ∧ Portion f R C x y c

def Adaptive (f : X → Y → Bool) (u : ℝ) (c : ℕ) :=
  ∀ (R : Finset X) (C : Finset Y), Advantage f R C u c

theorem Portion.transpose (h : Portion f R C x y c) :
    Portion (Function.swap f) C R (1-y) (1-x) c := by
  obtain ⟨A,B,ha,hb,hx,hy,hp⟩ := h
  exact ⟨B,A,hb,ha,hy,by simpa using hx,Polar.transpose hp⟩

theorem Advantage.transpose (h : Advantage f R C u c) :
    Advantage (Function.swap f) C R u c := by
  obtain ⟨x,y,hx,hy,hu,h⟩ := h
  exact ⟨_,_,by linarith,by linarith,by linarith,h.transpose⟩

theorem Adaptive.transpose (h : Adaptive f u c) :
    Adaptive (Function.swap f) u c := fun U V => (h V U).transpose

theorem Advantage.weaken (h : Advantage f R C u c) (htu : t ≤ u) (hcd : c ≤ d) :
    Advantage f R C t d := by
  obtain ⟨x,y,hx,hy,hu,A,B,ha,hb,h₁,h₂,P,hd,he⟩ := h
  exact ⟨x,y,hx,hy,htu.trans hu,A,B,ha,hb,h₁,h₂,P,hd.trans hcd,he⟩

theorem Adaptive.weaken (h : Adaptive f u c) (htu : t ≤ u) (hcd : c ≤ d) :
    Adaptive f t d := fun R C => (h R C).weaken htu hcd

theorem Adaptive.uniform (h : Adaptive f u c) : Frequent f u u c := by
  intro R C
  obtain ⟨x,y,hx,hy,hu,A,B,ha,hb,h₁,h₂,hp⟩ := h R C
  exact ⟨A,B,ha,hb,(mul_le_mul_of_nonneg_right (by linarith : u ≤ x) (by positivity)).trans h₁,
    (mul_le_mul_of_nonneg_right (by linarith : u ≤ 1-y) (by positivity)).trans h₂,hp⟩

end LogRank.Polar
