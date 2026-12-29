import RankCompetition.TR05.JetTriangleLiftRead
import RankCompetition.TR05.JetTriangleLiftScale
import RankCompetition.TR05.JetTriangleResult

/-!
Complete all remaining factors using the verified lists, the growth estimate or the maximum-axis bound.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Triangle.Lift
open Twin.Test (Axes prod upper height)

theorem finite_range (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card=3) (ha : n B.z ≤ n B.x) (hb : n B.x < n B.y)
    (hz : ∀ j, n j ≤ n B.y) (hw : n B.y+2 ≤ n B.x+n B.z)
    (hm : ∀ j ∈ Sᶜ, n j ≤ n B.z)
    (hv : visit (n B.x) (n B.y) (n B.z) 10 (n B.z) [] = true) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨l,hx,hv⟩ := walk (hn _) (by omega) hn hz hv hm Axes.nil (disjoint_empty_right _)
  rw [union_empty] at hx
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨hh,hf⟩ := index_eq hn B
  obtain ⟨ht,hu,_⟩ := hx.count
  have h₁ : 1+∑ j, (n j-1) = width (n B.x) (n B.y) (n B.z) l := by
    rw [← sum_add_sum_compl S (fun j => n j-1),hh,ht,width]
    omega
  have h₂ : (∏ j, n j) = mass (n B.x) (n B.y) (n B.z) l := by
    rw [← prod_mul_prod_compl S n,hf,hu,mass,mul_comm]
  have h₃ := ambient (by omega) hn hr hg
  rw [h₁,h₂] at h₃
  have hp : r ≤ cap (n B.x) (n B.y) (n B.z) l :=
    (Nat.le_div_iff_mul_le (by omega : 0<width (n B.x) (n B.y) (n B.z) l)).mpr h₃
  rcases hv with he|he
  · exact of_square_bound hd hn hr hg B.y hz (by rw [h₁,h₂];exact of_decide_eq_true he)
  have h₄ : 0 < Sᶜ.card := by rw [card_compl,Fintype.card_fin,hs];omega
  rcases check_rows p hn B (by omega) ha hb hw Triangle.checked hm disjoint_compl_left
    hx h₄ he with ⟨k,h⟩|h
  · rw [show Sᶜ ∪ S = univ by ext; simp] at h
    exact Twin.use_reach p (by omega) hn hr hg ⟨_,k,hp,h⟩
  have hw' : heightAt n B.y = n B.x+n B.z-2+height l := by
    unfold heightAt
    rw [← add_sum_erase univ (fun j => n j-1) (mem_univ B.y.val),width] at h₁
    omega
  exact Twin.transpose_cost hd hn hr hg B.y hz hp (by rw [h₂,hw'];exact h)

theorem varying (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card=3) (ha : n B.z ≤ n B.x) (hb : n B.x < n B.y)
    (hz : ∀ j, n j ≤ n B.y) (hw : n B.y+2 ≤ n B.x+n B.z)
    (hm : ∀ j ∈ Sᶜ, n j ≤ n B.z)
    (hv : easy (n B.x) (n B.y) (n B.z) = true ∨ (96 ≤ n B.x ∧ n B.z ≤ 47)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  have ne : n B.x ≠ 8 ∨ n B.y ≠ 9 ∨ n B.z ≠ 8 := by
    by_contra! he
    rw [he.1,he.2.1,he.2.2] at hv
    revert hv
    decide +kernel
  have h := enter p hn B (by omega) ha hb hw ne Triangle.checked
  obtain ⟨hh,hf⟩ := index_eq hn B
  let u := ∑ i ∈ Sᶜ, (n i-1)
  have h₁ : 1+∑ j, (n j-1) = n B.x+n B.y+n B.z-2+u := by
    rw [← sum_add_sum_compl S (fun j => n j-1),hh]
    unfold u; omega
  have h₂ : (∏ j, n j) = (∏ j ∈ Sᶜ, n j)*(n B.x*n B.y*n B.z) := by
    rw [← prod_mul_prod_compl S n,hf,mul_comm]
  have h₃ := ambient (by omega) hn hr hg
  rw [h₁,h₂] at h₃
  have h₄ : 0 < Sᶜ.card := by rw [card_compl,Fintype.card_fin,hs];omega
  rcases Lift.scale hn disjoint_compl_left hh hf rfl h₄ (by omega) ha hb hw hm h₃ h hv with hg' | hg'
  · rw [show Sᶜ ∪ S = univ by ext; simp] at hg'
    exact Twin.use_reach p (by omega) hn hr hg hg'
  exact of_square_bound hd hn hr hg B.y hz (by rw [h₁,h₂];exact hg')

end Triangle.Lift

end RankCompetition.TR05.Jet
