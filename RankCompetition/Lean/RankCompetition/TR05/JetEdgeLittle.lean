module

public import RankCompetition.TR05.JetEdgeSmall
public import RankCompetition.TR05.JetEdgeRegular

/-!
The last short lists require at most two extra axes on top of the initial frame.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j l w u z M P : ℕ}

theorem small_lift (hn : ∀ j, 2 ≤ n j) (ht : Disjoint T S)
    (hs : (∑ j ∈ T, (n j-1)) = u)
    (he : (∑ j ∈ S, (n j-1)) = a+b+c-3) (hf : (∏ j ∈ S, n j) = a*b*c)
    (hm : ∀ j ∈ T, n j ≤ a)
    (ha : 2 ≤ a) (hb : 96 ≤ b) (hc : a+b-1 ≤ c) (hl : c < a+b-2+u)
    (hx : T.card*a < 5)
    (hr : r*(a+b+c-2+u) ≤ (∏ j ∈ T, n j)*(a*b*c))
    (h : ExistsAt p S (a*b/2) a) : Twin.Reaches p (T ∪ S) r := by
  have hu : 2 ≤ u := by omega
  have hd : 1 ≤ T.card := by
    by_contra! h
    rw [card_eq_zero.mp (show T.card=0 by omega),sum_empty] at hs
    omega
  have h₁ := Nat.mul_le_mul_left T.card ha
  have h₂ := Nat.mul_le_mul_right a hd
  rcases (show T.card=1 ∨ T.card=2 by omega) with e|e
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    have hi := hm i (mem_singleton_self _)
    rw [sum_singleton] at hs
    subst u
    rw [prod_singleton] at hr
    obtain ⟨v,hv,hv',hr',hw⟩ := small_fourth (by omega) (by omega) hb hc hl (hn i) hi hr
    rw [singleton_union]
    exact ⟨_,_,hr',(h.down hv hv').more (disjoint_singleton_left.mp ht)
      (by omega) (by rw [he,hf];exact hw)⟩
  have h₂' : a=2 := by rw [e] at hx;omega
  subst a
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp e
  have hi : n i=2 := (hm i (mem_insert_self ..)).antisymm (hn i)
  have hj : n j=2 := (hm j (by simp)).antisymm (hn j)
  simp [hij,hi,hj] at hs
  have hu' : u=2 := by omega
  subst u
  have hc' : c=b+1 := by omega
  subst c
  rw [prod_insert (by simpa using hij : i∉({j} : Finset _)),prod_singleton,hi,hj] at hr
  obtain ⟨hr',ht',hw⟩ := small_double (by omega : 4≤b) hr
  obtain ⟨hi',h'⟩ := disjoint_insert_left.mp ht
  have hj' := disjoint_singleton_left.mp h'
  rw [show 2*b/2=b by omega] at h
  have h₃ := h.more hj' (by omega) (by rw [he,hf,hj];exact ht')
  have h₄ := h₃.down (by omega : 2≤2*b-1) (by rw [hj];omega)
  have hw' := h₄.more (by simp [hij,hi'] : i∉insert j S) (by omega) (by
    rw [sum_insert hj',prod_insert hj',hi,hj,he,hf]
    exact hw)
  rw [insert_union,singleton_union]
  exact ⟨_,_,by rw [hi];exact hr',hw'⟩

end RankCompetition.TR05.Jet.Edge
