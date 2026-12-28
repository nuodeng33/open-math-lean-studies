module

public import LogRank.SpreadBarrier
public import LogRank.WordMenu

/-! Compatibility on the two sides of a table, without assuming the relation is transitive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

def Fits (E : A → A → Prop) (t : A → B) :=
  ∀ a b, t a = t b → E a b

def dual (f : X → Y → Bool) (R : X → X → Prop) (y z : Y) :=
  ∀ x w, R x w → word f y x + word f z x = word f y w + word f z w

omit [Fintype X] [Fintype Y] in
theorem dual_refl (f : X → Y → Bool) (R : X → X → Prop) (y : Y) : dual f R y y :=
  fun _ _ _ => (bsum _).trans (bsum _).symm

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem compatible {f : X → Y → Bool} {p : X → A} {q : Y → B}
    {u : X → B → ZMod 2} {v : A → Y → ZMod 2}
    (he : ∀ x y, word f y x = u x (q y) + v (p x) y) :
    Fits (dual f (fun x w => p x = p w)) q := by
  intro y z hy x w hx
  simp only [he,hy,hx]
  rw [add_add_add_comm,bsum,zero_add,add_add_add_comm,bsum,zero_add]

omit [Fintype X] [Fintype Y] in
theorem split_compatible [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    {R : X → X → Prop} {p : X → A} {q : Y → B}
    (hp : Fits R p) (hq : Fits (dual f R) q) :
    Divided f (Fintype.card A * Fintype.card B) := by
  let x₀ (x : X) := Function.invFun p (p x)
  let u (x : X) (j : B) :=
    word f (Function.invFun q j) x + word f (Function.invFun q j) (x₀ x)
  let v (i : A) (y : Y) := word f y (Function.invFun p i)
  refine ⟨A,B,inferInstance,inferInstance,p,q,u,v,le_rfl,?_⟩
  intro x y
  have hx : p x = p (x₀ x) := Function.apply_invFun_apply.symm
  have hy : q y = q (Function.invFun q (q y)) := Function.apply_invFun_apply.symm
  have hh := hq y _ hy x _ (hp x _ hx)
  exact (show ∀ a b c d : ZMod 2, a+b=c+d → a=b+d+c by decide) _ _ _ _ hh

end LogRank.Spread
