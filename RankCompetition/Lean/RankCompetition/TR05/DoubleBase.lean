module

public import RankCompetition.TR05.DoubleModel

/-!
A mixed minor for a dimension list is valid in every occurrence of
that multiset of sizes. The original order of factors is retained.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Confluence
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}

open RankCompetition.TR05.Confluence.Band.Search

def Ready (l : List ℕ) (k : ℕ) : Prop :=
  ∀ {D : ℕ} {m : Fin D → ℕ} {T : Finset (Fin D)}, FitsList m T l →
    ∀ p : Full m, Band.Fits (chart p T) k

def valid (l : List ℕ) (π : Fin h → Fin l.length)
    (x : Positions h k) (rows : List (List (Fin h))) :=
  balanced l.get π &&
    (List.finRange k).all (fun i => (List.finRange h).all fun j => decide (0 < x i j)) &&
    rows.all fun s => decide (s.map π).Nodup

theorem ready {l : List ℕ} {x u : Positions h k} {π : Fin h → Fin l.length}
    {rows : List (List (Fin h))} {cert : List ℕ} {b p M : ℕ}
    (hv : valid l π x rows = true) (ht : run b p M x u rows cert = true) :
    Ready l k := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.mem_finRange,forall_const] at hv
  obtain ⟨⟨hb,hx⟩,hr⟩ := hv
  have hc := clean (fun s (hs : s ∈ rows) => List.Nodup.of_map _ (hr _ hs)) ht
  intro d n S he a
  obtain ⟨e,hm⟩ := enumerate_coords l he a hb
  exact test a e hc hx (fun s hs => realize_row hm (hr s hs))

end RankCompetition.TR05.Radix.Doubles
