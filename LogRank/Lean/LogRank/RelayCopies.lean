module

public import LogRank.RelaySelect

/-! Every sample has a large copy, up to transposition and one constant output flip, in nearly all public changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def Copies [Fintype X] [Fintype Y] (f : X → Y → Bool) (N : A → B → Bool) :=
  ∃ (R : Finset X) (C : Finset Y), 15*Fintype.card X ≤ 16*R.card ∧
    15*Fintype.card Y ≤ 16*C.card ∧
    ∃ (a : C → A) (b : R → B) (p : Bool), ∀ x y, N (a y) (b x) = (f x.val y.val ^^ p)

variable {M : A → B → Bool} {l : Left m t q Y → A} {v : V → Y}
  {H : B → Fin m → Finset (Fin t)}
variable [Fintype V]

variable {D : Tiles M b} {f : X → Y → Bool} {e : Right m t q X → B} {u : U → X}
  {τ : B → B}

variable [Fintype U] [Nonempty U] [Nonempty V]

theorem found (G : Tags D l v) (hr : Realizes f M l e) (hq : 64*(b+2) < q)
    (hp : ¬ Slice.Poor (reject G) (liftWord e u) τ) :
    Copies (fun i j => f (u i) (v j)) (Translates.change τ M) := by
  obtain ⟨w,j,R,L,p,hR,hL,he⟩ := select G hp
  obtain ⟨a,hx,hy⟩ := joint hR hL hq
  choose x hx' ha using fun i : proj L a => in_proj i.property
  choose θ hθ hb using fun y : choices (proj R (w j)) a => witnesses y
  refine ⟨_,_,hx,hy,fun y => assign l v j (θ y),fun i => chosenColumn e u w (x i),p,?_⟩
  intro i y
  have hh : M (assign l v j (θ y)) (chosenColumn e u w (x i)) = f (u i.val) (v y.val) := by
    rw [assign,chosenColumn,hr]
    simp [outer,Axis.bundle,address,relabel,hb,ha]
  rw [Translates.change,hh,he _ (hθ y) _ (hx' i)]

theorem copies [Fintype I] [Fintype B] {T : I → B → B} (ht : Switchboard.Common T)
    (hr : Realizes f M l e) (hq : 64*(b+2) < q) (hs : 4194304*(b+1) ≤ t)
    (D : Tiles M b) (u : U → X) (v : V → Y) :
    ∃ E : Finset I, 2^m * E.card ≤ Fintype.card I ∧
      ∀ i ∉ E, Copies (fun x y => f (u x) (v y)) (Translates.change (T i) M) := by
  obtain ⟨G⟩ := tagging D l v (by omega)
  refine ⟨_,Slice.exception ht (reject_budget G (by omega) hs) (by omega) (liftWord e u),?_⟩
  intro i hi
  exact found G hr hq (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))

end LogRank.Relay
