import RankCompetition.TR05.JetEdgeAxes
import RankCompetition.TR05.JetParityRange

/-!
Balance including equality, with the Gaussian weighted induced-volume model and generic complex identifiability.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Edge.Balance
variable {u : ℕ}

theorem center (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (B : Three S)
    (hz : ∀ i, n i ≤ n B.z) (hab : n B.x ≤ n B.y)
    (hm : ∀ i∈Sᶜ, n i ≤ n B.x) (ht : (∑ j∈Sᶜ, (n j-1)) = u)
    (hu : 2 ≤ u) (he : n B.z=n B.x+n B.y-2+u) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let M := (∏ j∈Sᶜ,n j)*(n B.x*n B.y)
  have ha := hn B.x
  have hb := hn B.z
  obtain ⟨h₁,h₂,h₃⟩ := dimensions hn B ht
  have h₄ : 1+∑ j,(n j-1) = 2*n B.z := by omega
  have h₅ : (∏ j,n j)=M*n B.z := by rw [h₂,← mul_assoc]
  have h₆ : heightAt n B.z=n B.z := h₃.trans he.symm
  have hs : r≤M/2 := by
    have h := ambient (by omega) hn hr hg
    rw [h₄,h₅,← mul_assoc] at h
    exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      (Nat.le_of_mul_le_mul_right h (by omega))
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  have go (h : Twin.Reaches p (Sᶜ ∪ S) (M/2)) : InfiniteMean n r ∧ FiniteAngularMean n r := by
    obtain ⟨t,k,hk,h'⟩ := h
    rw [show Sᶜ ∪ S=univ by ext; simp] at h'
    exact Twin.use_reach p (by omega) hn hr hg ⟨t,k,hs.trans hk,h'⟩
  rcases le_or_gt (n B.y) 10 with h|h
  · rcases small_range p hn B disjoint_compl_left ht hm hu hab h he with h'|h'|h'
    · exact go h'
    · exact of_square_bound hd hn hr hg B.z hz (by rw [h₄,h₅]; exact Nat.mul_le_mul_right _ h')
    apply Twin.transpose_cost hd hn hr hg B.z hz hs
    rw [h₆,h₅]
    exact Nat.mul_le_mul_right _ h'
  exact go (full p hn B disjoint_compl_left ht hm hu hab h he)

end Edge.Balance

/-- The endpoint is included in every order and for every admissible rank. -/
theorem at_half (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (z : Fin d) (hz : ∀ j, n j ≤ n z)
    (hl : n z ≤ heightAt n z) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hl.eq_or_lt with he|he
  · obtain ⟨S,B,rfl,hab,hm⟩ := Edge.ordered hd n z
    let u := ∑ i∈Sᶜ,(n i-1)
    have hu := (Edge.dimensions hn B (u:=u) rfl).2.2
    by_cases h : u≤1
    · have := hn B.x
      exact Edge.triangle hd hn hr hg B hz (by omega)
    have hc : 0 < Sᶜ.card := by
      by_contra! hh
      unfold u at h
      rw [card_eq_zero.mp (by omega : Sᶜ.card=0),sum_empty] at h
      omega
    rw [card_compl,Fintype.card_fin,Edge.three_card B] at hc
    exact Edge.Balance.center (by omega) hn hr hg B hz hab hm (u:=u) rfl (by omega) (he.trans hu)
  exact below_half hd hn hr hg z hz he

/-- As soon as no factor dimension exceeds half the affine tangent
dimension of a rank-one summand, both assertions about the two means hold. -/
theorem balanced_all (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hl : ∀ i, 2*n i ≤ 1+∑ j,(n j-1)) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨z,_,h⟩ := exists_max_image univ n (show (univ : Finset (Fin d)).Nonempty from
    ⟨⟨0,by omega⟩,mem_univ _⟩)
  have := hn z
  have h₁ := hl z
  rw [← add_sum_erase univ (fun j => n j-1) (mem_univ z)] at h₁
  exact at_half hd hn hr hg z (fun j => h j (mem_univ _)) (by unfold heightAt;omega)

end RankCompetition.TR05.Jet
