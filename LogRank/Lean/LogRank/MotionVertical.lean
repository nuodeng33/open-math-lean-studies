module

public import LogRank.MotionFocus

/-! One interactive protocol for each fixed shift, shared by all orbit labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

def turn (t : G) (u : Q × G) := (u.1,t+u.2)

def Vertical (f : X → Q × G → Bool) (c : ℕ) :=
  ∀ t : G, Computes (Translates.change (turn t) f) c

abbrev Chart (h c : ℕ) := Fin (power (c+1)) → Fin h

structure Detector (J : Type) [Fintype J] (f : X → Q × G → Bool) (A : Finset X)
    (W S : Finset (Q × G)) (F : G → Matrix J J ℝ) (v : Q × G → J → ℝ) : Prop where
  short : ∀ t, Contractive (F t)
  symm : ∀ t, (F t)ᵀ = F t
  pos : ∀ t a, 0 ≤ response (F t) a
  low : ∀ t, avg S (fun y => response (F t) (v y)) ≤ 1/64
  unit : ∀ y ∈ S, en (v y) ≤ 1
  high : ∀ y ∈ S, ∀ z ∈ over W y.1, balanced f A (size f A W) y (y.1,z) →
    1/2 ≤ response (F (y.2+z)) (v y)

omit [Fintype G] in
theorem detect (hG : Spread.Binary G) (hf : Vertical f c) (ha : A.Nonempty)
    (hn : ¬ Drop f A W d) (hL : 2*size f A W*2^c ≤ 2^d)
    (hs : S.Nonempty) (hsw : S ⊆ W)
    (a : Fin (size f A W) → A) (M : Matrix (Fin (size f A W)) (Fin (size f A W)) ℝ)
    (hu : ∀ y ∈ S, en (dir (M *ᵥ coords f a y)) = 1)
    (ht : Periods.Thin (power (c+1)) S (fun y => dir (M *ᵥ coords f a y))) :
    ∃ F v, Detector (Chart (size f A W) c) f A W S F v := by
  choose V hdim hm using fun t => projected_spaces ha hn hL (hf t) a M
  choose F he hsym hpos hlow hhigh using fun t => twice hs hu ht (V t) (hdim t) (fitted c)
  let v := fun y => mono (dir (M *ᵥ coords f a y)) (power (c+1))
  refine ⟨F,v,he,hsym,hpos,hlow,?_,?_⟩
  · intro y hy
    unfold v
    rw [en_mono,hu _ hy,one_pow]
  intro y hy z hz h
  have hh : turn (y.2+z) y = (y.1,z) := by
    rw [turn,add_comm y.2 z,add_assoc,hG y.2,add_zero]
  have h₁ : turn (y.2+z) y ∈ W := hh.symm ▸ over_mem.mp hz
  obtain ⟨i,hi⟩ := hm (y.2+z) y (hsw hy) h₁ (by rw [hh];exact h)
  exact hhigh _ y hy i hi

end LogRank.Motion
