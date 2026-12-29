import RankCompetition.TR05.JetTwinSelect
import RankCompetition.TR05.JetTwinChoice
import RankCompetition.TR05.JetCopiesLong

/-!
Two equal largest dimensions at arbitrary order. There is no lower bound
on any other dimension beyond the lower bound in the problem.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Twin

theorem few (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (B : Three S)
    (hs : S.card=3) (he : n B.x=n B.y) (hz : ∀ j, n j ≤ n B.y)
    (hm : ∀ j ∈ Sᶜ, n j ≤ n B.z)
    (ht : n B.z ≤ 17) (hb : 2048 ≤ n B.y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨hh,hf⟩ := ordinary_bound hn B he
  let u := ∑ j ∈ Sᶜ, (n j-1)
  have h₁ : 1+∑ j, (n j-1) = n B.y+n B.y+n B.z-2+u := by
    rw [← sum_add_sum_compl S (fun j => n j-1),hh]
    unfold u
    omega
  have h₂ : (∏ j, n j) = (∏ j ∈ Sᶜ, n j)*(n B.y*n B.y*n B.z) := by
    rw [← prod_mul_prod_compl S n,hf,mul_comm]
  have h₃ := ambient hd hn hr hg
  rw [h₁,h₂] at h₃
  rcases small_choice hn disjoint_compl_left hh hf rfl (hn _) ht hb hm h₃
      (tiny_core p hn B he ht hb) with g|⟨hg',h⟩
  · rw [show Sᶜ ∪ S = univ by ext; simp] at g
    obtain ⟨_,_,hle,I,U,b,hb,rfl,_,hk,hf⟩ := g
    exact of_frame p hd hn hr hg hb hle hk hf
  have hd' : 4 ≤ d := by rw [card_compl,Fintype.card_fin,hs] at hg';omega
  rcases h with h|h
  · exact of_square_bound hd' hn hr hg B.y hz (by rw [h₁,h₂];exact h)
  have hx : heightAt n B.y = n B.y+n B.z-2+u := by
    unfold heightAt
    rw [← add_sum_erase univ (fun j => n j-1) (mem_univ B.y.val)] at h₁
    omega
  apply largest hd' hn hr hg B.y hz
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n B.y)
  rw [hx,mul_comm (sizeAt _ _),sizeAt,mul_prod_erase _ _ (mem_univ _),h₂]
  exact h

theorem wide (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (B : Three S)
    (hs : S.card=3) (he : n B.x=n B.y) (hz : ∀ j, n j ≤ n B.y)
    (ht : 18 ≤ n B.z) (hb : 224 ≤ n B.y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  have h₀ := main_core p hn B he ht (hz _) hb
  obtain ⟨hh,hf⟩ := ordinary_bound hn B he
  have hl := hz B.z
  by_cases h : 24 ≤ n B.z
  · exact of_large_core hd hn hr hg B.y hz (by omega) hs.ge (by omega) (by
      rw [hf,sq,mul_comm 24];exact Nat.mul_le_mul_left _ h) p (by
        obtain ⟨I,U,b,hm,hs',hk,hw,g⟩ := h₀
        exact ⟨I,U,b,hm,hs',by omega,hw,g⟩)
  exact of_narrow_core hd hn hr hg B.y hz (by omega) hs.ge (by omega)
    (by rw [hf,sq,mul_comm 16];exact Nat.mul_le_mul_left _ (by omega)) p h₀ (by omega) (by omega)

end Twin

/-- All admissible ranks and any number of other factors, of arbitrary
sizes between two and the largest size. -/
theorem tied_max (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (y z : Fin d) (hyz : y ≠ z) (he : n y = n z)
    (hz : ∀ j, n j ≤ n z) (hb : 2048 ≤ n z) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨S,B,hs,rfl,rfl,hm⟩ := Twin.choose_axes n hd y z hyz
  rcases le_or_gt (n B.z) 17 with ht|ht
  · exact Twin.few hd hn hr hg B hs he hz hm ht hb
  exact Twin.wide hd hn hr hg B hs he hz ht (by omega)

end RankCompetition.TR05.Jet
