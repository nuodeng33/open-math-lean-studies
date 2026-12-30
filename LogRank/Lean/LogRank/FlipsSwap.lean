module

public import LogRank.BracketJoint

/-! Encode the independent swaps by one trace on the first list.
The second list and the chosen heavy set need no extra index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flips

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z I : Type} {a b d h k m n r s t : ℕ}


abbrev Row (Z : Type) (n : ℕ) := Fin n → Z

def turn (p q : Row Z n) (c : Row Bool n) : Row Z n :=
  fun j => if c j then q j else p j

def view (p : Row Z n) (A : Finset Z) : Row Bool n :=
  fun j => decide (p j ∈ A)

theorem recover (p q : Row Z n) (c : Row Bool n) :
    turn (turn p q c) (turn q p c) c = p := by
  funext i
  cases h : c i <;> simp [turn,h]

theorem read (p : Row Z n) {A : Finset Z} (hp : ∀ j, p j ∉ A)
    (q : Row ↥A n) (c : Row Bool n) :
    view (turn p (fun j => q j) c) A = c := by
  funext i
  cases h : c i <;> simp [turn,h,view,hp]

variable [Fintype I] {B : I → Finset Z}

def tags (B : I → Finset Z) (p : Row Z n) := univ.image fun i => view p (B i)

abbrev Tickets (B : I → Finset Z) (u : Row Z n → I) :=
  Σ p : Row Z n, Row ↥(B (u p)) n × Row Bool n

def send (B : I → Finset Z) (u : Row Z n → I)
    (e : ∀ p : Row Z n, ↥(tags B p) ↪ Fin m) (a : Tickets B u) :
    Row Z n × Row Z n × Fin m :=
  let p := a.1
  let q := fun j => (a.2.1 j).val
  let c := a.2.2
  let l := turn p q c
  (l,turn q p c,e l ⟨view l (B (u p)),mem_image_of_mem (fun i => view l (B i)) (mem_univ _)⟩)

theorem inject (u : Row Z n → I) (h : ∀ p j, p j ∉ B (u p))
    (e : ∀ p : Row Z n, ↥(tags B p) ↪ Fin m) :
    Function.Injective (send B u e) := by
  rintro ⟨p,q,c⟩ ⟨p',q',c'⟩ hsend
  simp only [send,Prod.mk.injEq] at hsend
  obtain ⟨h₁,h₂,h₃⟩ := hsend
  have he : c = c' := by
    have H (l l' : Row Z n) (i i' : I)
        (m : view l (B i) ∈ tags B l) (m' : view l' (B i') ∈ tags B l')
        (h₁ : l = l') (h₂ : e l ⟨_,m⟩ = e l' ⟨_,m'⟩) :
        view l (B i) = view l' (B i') := by
      subst l'
      exact congrArg Subtype.val ((e l).injective h₂)
    exact ((read p (h p) q c).symm.trans
      (H _ _ (u p) (u p') (mem_image_of_mem _ (mem_univ _))
        (mem_image_of_mem _ (mem_univ _)) h₁ h₃)).trans (read p' (h p') q' c')
  subst c'
  have hp : p = p' := by
    rw [← recover p (fun j => (q j).val) c,h₁,h₂,recover]
  subst p'
  have hq : q = q' := by
    have ha := recover (fun j => (q j).val) p c
    rw [h₁,h₂,recover] at ha
    exact funext fun j => Subtype.ext (congrFun ha.symm j)
  subst q'
  rfl

end LogRank.Flips
