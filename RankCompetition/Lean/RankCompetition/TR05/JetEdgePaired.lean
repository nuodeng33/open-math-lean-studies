import RankCompetition.TR05.JetEdgeFrame
import RankCompetition.TR05.JetMaximum

/-!
The paired three-factor test on the complement of a single extra axis.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Edge
open Twin.Test (Axes height prod upper)
open Triangle.Lift (width mass cap)
variable {l : List ℕ} {s a b c u w : ℕ}

theorem paired_single (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hx : Axes n Sᶜ l)
    (hs : r≤s) (hp : paired (n B.x) (n B.y) (n B.z) l s = true) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have heq (T : Finset (Fin d)) (he : T=Sᶜ) (hy : Axes n T l) :
      InfiniteMean n r ∧ FiniteAngularMean n r := by
    cases hy with
    | nil => contradiction
    | @step i T l hi hy =>
      cases hy with
      | step _ _ => contradiction
      | nil =>
        have hc : univ.erase i = S := by
          ext j
          have hz : j ∈ insert i (∅ : Finset (Fin d)) ↔ j∈Sᶜ := by rw [he]
          simp at hz
          simp [hz]
        simp only [paired,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,pair] at hp
        obtain ⟨h₁,h₂⟩ := hp
        have h₃ : MaxAxis.Choice (n B.x) (n B.y) (n B.z) (upper s (n i)) := by
          rcases h₂ with (h|h)|h
          · exact .inl ⟨_,h⟩
          · exact .inr (.inl ⟨_,h⟩)
          exact .inr (.inr ⟨_,h⟩)
        have hu : whole r (n i)+1 ≤ upper s (n i) := by
          rw [← Twin.Test.roof_bound (hr.trans hs) (by have := hn i;omega)]
          exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right hs 1))
        let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
        apply transpose_axis p (by omega) hn hr hg i
        · rw [hc]
          exact (MaxAxis.three_ordinary p hn B h₃).down hu
        obtain ⟨hh,hf⟩ := Triangle.Lift.index_eq hn B
        rw [heightAt,sizeAt,hc,hh,hf]
        exact (Nat.add_le_add_right (Nat.add_le_add hs (Nat.mul_le_mul_right _ hu)) 1).trans h₁
  exact heq _ rfl hx

end Edge

end RankCompetition.TR05.Jet
