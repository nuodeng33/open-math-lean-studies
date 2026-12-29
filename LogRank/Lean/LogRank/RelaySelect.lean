module

public import LogRank.RelayTags

/-! Choose a single tile for a fixed outer word and one of its positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : A → B → Bool} {l : Left m t q Y → A} {v : V → Y}
  {H : B → Fin m → Finset (Fin t)}
variable [Fintype V]

variable {D : Tiles M b} {f : X → Y → Bool} {e : Right m t q X → B} {u : U → X}
  {τ : B → B}

theorem mass_label [Fintype Z] [Nonempty Z] (C : Finset Z)
    (hc : 7*Fintype.card Z ≤ 8*C.card) (a : Z → Tag b) :
    ∃ (j : Tag b) (W : Finset Z), W ⊆ C ∧ Fintype.card Z ≤ 2^(b+2)*W.card ∧
      W.Nonempty ∧ ∀ z ∈ W, a z = j := by
  obtain ⟨j,hh⟩ := Periods.largest (fun z : C => a z.val)
  rw [tag_count,Fintype.card_coe] at hh
  let W := C.filter fun z => a z = j
  have hs : C.card ≤ 2^(b+1)*W.card := by
    apply hh.trans
    apply Nat.mul_le_mul_left
    exact card_le_card_of_injOn Subtype.val (fun z hz =>
      mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩) Subtype.val_injective.injOn
  have ht : Fintype.card Z ≤ 2^(b+2)*W.card := by
    rw [pow_succ' 2 (b+1),mul_assoc]
    omega
  exact ⟨j,W,filter_subset _ _,ht,card_pos.mp
    (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ht)),fun _ hz => (mem_filter.mp hz).2⟩

def chosenColumn (e : Right m t q X → B) (u : U → X) (w : Fin m → Fin t)
    (x : Fin q → U) := e (w,u ∘ x)

def liftWord (e : Right m t q X → B) (u : U → X) (p : Axis.Query m t (Fin q → U)) :=
  chosenColumn e u p.1 p.2

theorem select [Fintype U] [Nonempty U] (G : Tags D l v)
    (hp : ¬ Slice.Poor (reject G) (liftWord e u) τ) :
    ∃ (w : Fin m → Fin t) (j : Fin m) (R : Finset (Picks t q V)) (L : Finset (Fin q → U))
        (p : Bool),
      63*Fintype.card (Fin q × V) ≤ 64*(proj R (w j)).card ∧
      Fintype.card (Fin q → U) ≤ 2^(b+2)*L.card ∧
      ∀ θ ∈ R, ∀ x ∈ L, M (assign l v j θ) (τ (chosenColumn e u w x)) = p := by
  unfold Slice.Poor at hp
  push Not at hp
  obtain ⟨w,j,hs⟩ := hp
  let z := τ ∘ chosenColumn e u w
  obtain ⟨a,L,hl,hd,⟨u₀,hu⟩,ha⟩ := mass_label _ hs (fun x => G.chosen j (z x))
  have hh := permits G (z u₀) j (w j) (mem_filter.mp (hl hu)).2
  rw [ha _ hu] at hh
  refine ⟨w,j,sectionAt D l v j a,L,a.1,hh,hd,?_⟩
  intro θ hθ x hx
  have ht := G.valid j (z x)
  rw [ha _ hx] at ht
  exact D.read a _ (mem_filter.mp hθ).2 _ ht

end LogRank.Relay
