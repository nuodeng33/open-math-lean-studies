import RankCompetition.TR05.HighFormats
import RankCompetition.TR05.JetTie

/-!
An arbitrary partition of the given rank can witness divergence of the
ordinary mean. All blocks may be long. The proof does not assume that
a lower format is identifiable. The rank hypothesis below is a sufficient
condition, and its existence in all formats is a separate question.
-/

set_option autoImplicit false
noncomputable section

open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ}

theorem of_partition (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) {I : Type} [Fintype I]
    (b : I → ℕ) (hb : ∀ j, 0 < b j) (hs : ∑ j, b j = r) (hl : Fintype.card I < r)
    (ha : Attains (radialMask (chart p univ)) b
      (r * (∑ j, (n j - 1)) + Fintype.card I)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨x,hx⟩ := Pair.Block.unrestricted_tangents p (by omega)
    (fun i => by have := hn i;omega) hr hg
  let _ : DecidableEq (Coord p univ) := fun a b => Classical.propDecidable (a = b)
  have ho := chart_regular (chart p univ) x hx
  obtain ⟨J,t,w,hw,hsw,hcard,hw'⟩ := descend _ none
    (fun _ => none_mem_insertNone) ho (r-(Fintype.card I+1)) hb hs (by omega)
    (by rw [Fintype.card_option,card_coord,mul_add,mul_one];omega) ha
  obtain ⟨a,ha',hother⟩ := unique_large hw (hcard.trans hsw.symm)
  obtain ⟨u,hu⟩ := hw'
  have hgood := final_good (chart p univ) hw ha' hother u (by rw [hcard];exact hu)
  let e : Unit ⊕ Unit ⊕ {j // j ≠ a} ≃ Fin r :=
    Fintype.equivFinOfCardEq (by
      have hcnt : Fintype.card {j // j ≠ a} + 1 = Fintype.card J := by
        rw [← Fintype.card_option]
        exact Fintype.card_congr (Equiv.optionSubtypeNe a)
      simp only [Fintype.card_sum,Fintype.card_unit]
      omega)
  obtain ⟨_,_,_,hne,ht,hc⟩ := Pair.Block.slot_test e () _ hgood
  exact ⟨Pair.infinite_of_test hd hn hr hg hne ht hc,Pair.angular hd hn hr hg⟩

/-- For a single polynomial path it suffices to reach the indicated
rank on the coefficient of order r−1. -/
theorem of_one_path (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (ha : Attains (radialMask (chart p univ)) (fun _ : Unit => r)
      (r * (∑ j, (n j - 1)) + 1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  of_partition p hd hn hr hg (fun _ : Unit => r) (by intro;omega)
    (by simp) (by rw [Fintype.card_unit];omega) ha

end RankCompetition.TR05.Jet
