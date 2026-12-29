module

public import RankCompetition.TR05.JetTriangleLiftSwap
public import RankCompetition.TR05.JetTriangleLiftTable

/-!
A successful leaf gives the original full frame or the shifted maximum-axis estimate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Triangle.Lift
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane
open Twin.Test (Axes upper prod height)

theorem swap_single (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (ha : n B.z ≤ n B.x) (hb : n B.x ≤ n B.y) (hm : ∀ i ∈ T,n i ≤ n B.z)
    (hd : Disjoint T S) {l : List ℕ} (hx : Axes n T l)
    (h : turnTest (n B.x) (n B.y) (n B.z) l t = true) :
    ∃ k, ExistsAt p (T ∪ S) t k := by
  cases hx with
  | nil => contradiction
  | @step i T l hi he =>
    cases he with
    | nil =>
      rw [insert_union,empty_union]
      exact swap_ok p hn B (disjoint_insert_left.mp hd).1 (hm i (mem_insert_self _ _))
        ha hb h
    | step _ _ => contradiction

theorem check_rows (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (hc : 3 ≤ n B.z) (ha : n B.z ≤ n B.x) (hb : n B.x < n B.y)
    (hw : n B.y+2 ≤ n B.x+n B.z) (tab : Covered 2 240)
    (hm : ∀ i ∈ T,n i ≤ n B.z) (hd : Disjoint T S)
    {l : List ℕ} (hx : Axes n T l) (ht : 0 < T.card)
    (h : last (n B.x) (n B.y) (n B.z) l = true) :
    let t := cap (n B.x) (n B.y) (n B.z) l
    (∃ k, ExistsAt p (T ∪ S) t k) ∨
      (t+upper t (n B.y)*(n B.x+n B.z-2+height l-1))*n B.y ≤ mass (n B.x) (n B.y) (n B.z) l := by
  intro t
  have go (k : ℕ) (h : run (n B.x) (n B.y) (n B.z) k l t = true) :
      ∃ k', ExistsAt p (T ∪ S) t k' :=
    ⟨_,run_ok hn (index_eq hn B).1 (index_eq hn B).2
      (fun _ => base_test p hn B hc ha hb hw tab) hx hd h⟩
  simp only [last,Bool.or_eq_true,List.isEmpty_iff,decide_eq_true_eq] at h
  rcases h with (((((((he|he)|he)|he)|he)|he)|he)|he)|he
  · subst l
    rw [hx.count.2.2] at ht
    simp at ht
  · exact Or.inr he
  · exact Or.inl (go _ he)
  · exact Or.inl (go _ he)
  · exact Or.inl (go _ he)
  · exact Or.inl (go _ he)
  · exact Or.inl (go _ he)
  · exact Or.inl (go _ he)
  exact Or.inl (swap_single p hn B ha hb.le hm hd hx he)

end Triangle.Lift

end RankCompetition.TR05.Jet
