import RankCompetition.TR05.JetTwinMiddle
import RankCompetition.TR05.JetTwinEntry
import RankCompetition.TR05.JetTwinResolve
import RankCompetition.TR05.JetTwinPanels

/-!
Every tuple of dimensions attaining its maximum in at least two coordinates.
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
variable {l : List ℕ}

theorem tall (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card=3) (he : n B.x=n B.y) (hz : ∀ j, n j ≤ n B.y)
    (hm : ∀ j ∈ Sᶜ, n j ≤ n B.z)
    (ht : n B.z ≤ 23) (hb : 64 ≤ n B.y) :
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
  have h₃ := ambient (by omega) hn hr hg
  rw [h₁,h₂] at h₃
  have h₄ : 0 < Sᶜ.card := by rw [card_compl,Fintype.card_fin,hs];omega
  have hp := at_top p hn B he (hz _) (by omega) (by omega)
  rw [budget,ite_eq_right (by omega : ¬ n B.y ≤ n B.z+4)] at hp
  rcases middle hn disjoint_compl_left hh hf rfl h₄ (hn _) ht hb hm h₃ hp
    (fun h => four_basis p hn B he h hb) with g|h|h
  · rw [show Sᶜ ∪ S = univ by ext; simp] at g
    exact use_reach p (by omega) hn hr hg g
  · exact of_square_bound hd hn hr hg B.y hz (by rw [h₁,h₂];exact h)
  have hx : heightAt n B.y = n B.y+n B.z-2+u := by
    unfold heightAt
    rw [← add_sum_erase univ (fun j => n j-1) (mem_univ B.y.val)] at h₁
    omega
  exact transpose_cost hd hn hr hg B.y hz le_rfl
    (by rw [hx,h₂,← Test.roof_bound hr (by omega : 0<n B.y)];exact h)

open Test

theorem from_test (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card=3) (he : n B.x=n B.y)
    (hz : ∀ j, n j ≤ n B.y) (hb : 5 ≤ n B.y)
    (hx : Test.Axes n Sᶜ l)
    (hw : Test.past (n B.z) (n B.y) l = true ∨ Test.last (n B.z) (n B.y) l = true) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨hh,hf⟩ := ordinary_bound hn B he
  obtain ⟨ht,hu,hv⟩ := hx.count
  have h₁ : 1+∑ j, (n j-1) = width (n B.z) (n B.y) l := by
    rw [← sum_add_sum_compl S (fun j => n j-1),hh,ht,width]
    omega
  have h₂ : (∏ j, n j) = Test.mass (n B.z) (n B.y) l := by
    rw [← prod_mul_prod_compl S n,hf,hu,Test.mass,mul_comm]
  have h₃ := ambient (by omega) hn hr hg
  rw [h₁,h₂] at h₃
  have hp : r ≤ cap (n B.z) (n B.y) l :=
    (Nat.le_div_iff_mul_le (by omega : 0<width (n B.z) (n B.y) l)).mpr h₃
  have goal (k : ℕ) (ht : Test.run (n B.z) (n B.y) k l (cap (n B.z) (n B.y) l) = true) :
      InfiniteMean n r ∧ FiniteAngularMean n r :=
    use_reach p (by omega) hn hr hg ⟨_,_,hp,Test.from_run p hn B he (hz _) hb hx ht⟩
  rcases hw with h|h
  · exact of_square_bound hd hn hr hg B.y hz (by rw [h₁,h₂];exact of_decide_eq_true h)
  simp only [Test.last,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.isEmpty_iff] at h
  rcases h with ((((h|h)|h)|h)|h)|⟨⟨ha,hb'⟩,hl⟩
  · subst l
    rw [card_compl,Fintype.card_fin,hs,List.length_nil] at hv
    omega
  · have hh' : heightAt n B.y = n B.y+n B.z-2+height l := by
      unfold heightAt
      rw [← add_sum_erase univ (fun j => n j-1) (mem_univ B.y.val),width] at h₁
      omega
    exact transpose_cost hd hn hr hg B.y hz hp (by rw [h₂,hh'];exact h)
  · exact goal _ h
  · exact goal _ h
  · exact goal _ h
  apply small_mixed hd hn hr hg B (he.trans hb') hb' ha hs
  rw [ha,hb',hl] at hp
  exact hp

end Twin

/-- Every order, every tuple of dimensions with a repeated maximum, and
every admissible rank. No numerical upper or lower cutoffs on size or rank
are required beyond the hypotheses of TR-05. -/
theorem equal_maximum (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (y z : Fin d) (hyz : y ≠ z) (he : n y=n z) (hz : ∀ j, n j ≤ n z) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    exact two_equal_largest_triple hn hr hg y z hyz he hz
  by_cases h : n z ≤ 4
  · exact four_all (by omega) hn hr hg (fun j => (hz j).trans h)
  obtain ⟨S,B,hs,rfl,rfl,hm⟩ := Twin.choose_axes n (by omega) y z hyz
  by_cases ht : 24 ≤ n B.z
  · exact Twin.substantial (by omega) hn hr hg B hs he hz ht
  by_cases hb : 64 ≤ n B.y
  · exact Twin.tall hd hn hr hg B hs he hz hm (by omega) hb
  have hv := Twin.Test.checked (n B.y) (by omega) (by omega)
    (n B.z) (hn B.z) (hz _) (by omega)
  obtain ⟨l,hx,hw⟩ := Twin.Test.walk (by omega : 3 ≤ n B.y) hn hz hv hm
    (Twin.Test.Axes.nil) (disjoint_empty_right _)
  rw [union_empty] at hx
  exact Twin.from_test hd hn hr hg B hs he hz (by omega) hx hw

end RankCompetition.TR05.Jet
