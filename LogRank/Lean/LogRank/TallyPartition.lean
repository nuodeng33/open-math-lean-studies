module

public import LogRank.TallyGraph
public import LogRank.BlockBounds

/-! From the block construction to hard clique versus stable-set intersection on a prescribed number of vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open BlockLift

/-- Represent every accepted cell by the unique key and the corresponding
short view of the row. Unused labels can be retained. -/
theorem partition (B : Board n) (hk : BlockLift.capacity n ≤ r) :
    ∃ L R, Unique (r := r) (relation B) L R := by
  have he (u : Key n) :
      Nonempty ((↥(window B u) → Letter) ↪ Fin (2^(2050*n))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];exact alphabet_size B u)
  let e (u : Key n) := Classical.choice (he u)
  let F := Key n × Fin (2^(2050*n))
  let g : F ↪ Fin r := (Fintype.equivFin F).toEmbedding.trans (Fin.castLEEmb hk)
  let code (u : Key n) (x : Square n) := g (u,e u (readBits B u x))
  let L (x : Square n) := {i | ∃ u, code u x = i}
  let R (y : Square n) := {i | ∃ u x, code u x = i ∧ accepts B u x y}
  have hit (u x y) (h : code u x ∈ R y) : accepts B u x y := by
    obtain ⟨v,z,hg,hz⟩ := h
    have hh := g.injective hg
    have hv : v = u := congrArg Prod.fst hh
    subst v
    exact same_read ((e u).injective (congrArg Prod.snd hh)) hz
  refine ⟨L,R,⟨fun x y => ?_,?_⟩⟩
  · rw [relation_iff]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨_,⟨u,rfl⟩,u,x,rfl,h⟩
    rintro ⟨_,⟨u,rfl⟩,h⟩
    exact ⟨u,hit _ _ _ h⟩
  rintro x y _ _ ⟨u,rfl⟩ hu ⟨v,rfl⟩ hv
  exact congrArg (fun w => code w x) (accepts_unique (hit _ _ _ hu) (hit _ _ _ hv))

/-- Hard graphs are obtained by labeling the one-rectangles. The lower
bound is only imposed on the complementary color. -/
theorem hard_graph (hm : 16 ≤ m) (hr : 2^(131328*m) ≤ r) :
    ∃ G : Graph r, ∀ k, Covers G.meet false k → 2^(m*m) ≤ k := by
  obtain ⟨B⟩ := board_exists (by omega : 0 < 64*m)
  have hk : BlockLift.capacity (64*m) ≤ r :=
    (capacity_le (64*m)).trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hr)
  obtain ⟨L,R,p⟩ := partition B hk
  obtain ⟨l,e,he⟩ := p.model
  refine ⟨graph L,fun k hc => ?_⟩
  have hh := hc.pullInputs l e
  simp only [he] at hh
  exact (board_bounds B rfl hm).2.2.2.1 k hh

end LogRank.Tally
