module

public import LogRank.RelayTable

/-! Project twice, first on the word side and then on the tuple side, under arbitrary repeated input labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {M : A → B → Bool}
  {l : Picks t q Y → A} {e : Input t q X → B}
  {T : I → B → B} {u : U → X} {v : V → Y}
variable [Fintype A] [Fintype B] [Nonempty B] [Fintype I] [Nonempty I]

omit [Fintype A] [Fintype B] [Nonempty B] in
theorem large (hb : Computes M b) (l : U → A) (r : V → B) [Fintype U] [Fintype V] :
    ∃ (D : Finset U) (S : Finset V) (p : Bool),
      Fintype.card U ≤ 2^(b+1)*D.card ∧ Fintype.card V ≤ 2^(b+1)*S.card ∧
      ∀ x ∈ D, ∀ y ∈ S, M (l x) (r y) = p := by
  have h := hb.pullInputs l r
  obtain ⟨D,_,S,_,hu,hv,p,hp⟩ := large_block_of_covers (Nat.two_pow_pos _)
    (h.covers false) (h.covers true) univ univ
  rw [card_univ,← two_mul,← pow_succ'] at hu hv
  exact ⟨D,S,p,hu,hv,hp⟩

omit [Fintype A] in
theorem typical (he : Includes f M l e) (ht : Switchboard.Common T)
    (hq : 64*(b+1) < q) (hs : 64*(b+1) < t)
    (hb : Computes M b) (hc : ∀ i, Computes (Translates.change (T i) M) c) :
    Typical f c := by
  intro U V _ _ _ _ u v
  let x₀ := Classical.choice ‹Nonempty B›
  let : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,S,p,hD,hS,hm⟩ := large hb
    (fun θ : Picks t q V => l (relabel v θ)) (fun i => T i x₀)
  obtain ⟨j,hj⟩ := at_one hD hs
  obtain ⟨i,hi⟩ := return_mass ht hS (pack e u j) x₀
  let Z := univ.filter fun x => T i (pack e u j x) ∈ S.image (fun j => T j x₀)
  obtain ⟨d,hx,hy⟩ := joint hj hi hq
  choose w hw hu using fun x : proj Z d => in_proj x.property
  choose θ hθ hv using fun y : choices (proj D j) d => witnesses y
  refine ⟨_,_,hx,hy,correct he i p (hc i) θ hv w hu ?_⟩
  intro x y
  obtain ⟨a,ha,he'⟩ := mem_image.mp (mem_filter.mp (hw x)).2
  rw [← he']
  exact hm _ (hθ y) a ha

end LogRank.Relay
