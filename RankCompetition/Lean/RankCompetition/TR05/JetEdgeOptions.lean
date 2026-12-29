module

public import RankCompetition.TR05.JetEdgeBranch
public import RankCompetition.TR05.JetEdgeTable
public import RankCompetition.TR05.JetEdgeFrame
public import RankCompetition.TR05.JetEdgeLittle

/-!
Uniform reduction to a frame, a product bound, or a direct three-factor test.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j w u z M P : ℕ}
open Twin.Test (Axes height prod upper)
open Triangle.Lift (width mass cap)
variable {l : List ℕ}

theorem spread (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hd : Disjoint T S) (hT : (∑ i ∈ T, (n i-1)) = u)
    (hab : n B.x ≤ n B.y)
    (hc : n B.x+n B.y-1 ≤ n B.z)
    (hl : n B.z < n B.x+n B.y-2+u)
    (hr : r*(n B.x+n B.y+n B.z-2+u) ≤ (∏ j ∈ T,n j)*(n B.x*n B.y*n B.z))
    (hx : Axes n T l)
    (h : line (n B.x) (n B.y) l=true) :
    Twin.Reaches p (T ∪ S) r ∨ Accept (n B.x) (n B.y) (n B.z) l := by
  obtain ⟨he,hf⟩ := Triangle.Lift.index_eq hn B
  have ht : height l=u := hx.count.1.symm.trans hT
  rw [← ht] at hT hl hr
  rcases select (l:=l) (hn B.x) hab hc hl h with ⟨hb,hp,hu,hv⟩|hk
  · left
    exact climb_half hn hd hT he hf (hn B.x) hab hr hp hu hx.count.2.2.ge hv
      (half_frame p hn B hab hb hc)
  exact .inr hk

theorem large (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hd : Disjoint T S) (hT : (∑ j∈T, (n j-1)) = u)
    (hm : ∀ j∈T, n j ≤ n B.x)
    (hab : n B.x ≤ n B.y) (hc : n B.x+n B.y-1 ≤ n B.z)
    (hl : n B.z < n B.x+n B.y-2+u)
    (hr : r*(n B.x+n B.y+n B.z-2+u) ≤ (∏ j ∈ T,n j)*(n B.x*n B.y*n B.z))
    (h₀ : 32 ≤ n B.x ∨ 96 ≤ n B.y) :
    Twin.Reaches p (T ∪ S) r ∨
      (n B.x+n B.y+n B.z-2+u)^2*n B.z ≤ (∏ j ∈ T,n j)*(n B.x*n B.y*n B.z) := by
  obtain ⟨he,hf⟩ := Triangle.Lift.index_eq hn B
  have h := half_frame p hn B hab (by omega) hc
  by_cases h₁ : 5 ≤ T.card*n B.x
  · exact regular hn hd hT he hf hm h₀ (hn B.x) hab hc hl h₁ hr h
  have hd' : 1 ≤ T.card := by
    by_contra! hu
    rw [card_eq_zero.mp (show T.card=0 by omega),sum_empty] at hT
    omega
  have := Nat.mul_le_mul_right (n B.x) hd'
  exact .inl (small_lift hn hd hT he hf hm (hn B.x) (by omega) hc hl (by omega) hr h)

theorem options (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hd : Disjoint T S) (hT : (∑ j∈T, (n j-1)) = u)
    (hm : ∀ j∈T, n j ≤ n B.x)
    (hab : n B.x ≤ n B.y) (hc : n B.x+n B.y-1 ≤ n B.z)
    (hl : n B.z < n B.x+n B.y-2+u)
    (hr : r*(n B.x+n B.y+n B.z-2+u) ≤ (∏ j ∈ T,n j)*(n B.x*n B.y*n B.z)) :
    Twin.Reaches p (T ∪ S) r ∨
    (n B.x+n B.y+n B.z-2+u)^2*n B.z ≤ (∏ j ∈ T,n j)*(n B.x*n B.y*n B.z) ∨
    ∃ l, Axes n T l ∧ Accept (n B.x) (n B.y) (n B.z) l := by
  by_cases ht : 32≤n B.x ∨ 96≤n B.y
  · exact (large p hn B hd hT hm hab hc hl hr ht).imp_right Or.inl
  have hv := table (n B.x) (n B.y) (hn _) (by omega) (hn _) hab (by omega)
  obtain ⟨l,hx,he⟩ := walk (hn _) hab hn hv hm le_rfl Axes.nil (disjoint_empty_right _)
  rw [union_empty] at hx
  rcases he with he|he
  · right;left
    rw [tall,decide_eq_true_eq,← hx.count.2.1,← hx.count.1,hT] at he
    have h₁ : n B.x+n B.y+n B.z-2+u ≤ 2*(n B.x+n B.y-2+u) := by omega
    have h₂ := Nat.pow_le_pow_left h₁ 2
    have h₃ := (show (n B.x+n B.y+n B.z-2+u)^2 ≤
        (∏ j∈T,n j)*(n B.x*n B.y) by nlinarith only [he,h₂])
    exact (Nat.mul_le_mul_right (n B.z) h₃).trans_eq (by ring)
  rcases spread p hn B hd hT hab hc hl hr hx he with h|h
  · exact .inl h
  exact .inr (.inr ⟨_,hx,h⟩)

end RankCompetition.TR05.Jet.Edge
