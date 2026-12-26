module

public import RankCompetition.TR05.BundleBudget

/-!
Choose the largest two axes without any restriction on the original
order of the modes. A list of the remaining sizes keeps multiplicity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

open Search
variable {d k a b c x : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)}

theorem join_size {i : Fin d} {l : List ℕ} (hi : i ∈ T)
    (hh : FitsList n (T.erase i) l) : FitsList n T (n i :: l) := by
  unfold FitsList at *
  have he : (T.erase i).cons i (notMem_erase _ _) = T :=
    (cons_eq_insert _ _ _).trans (insert_erase hi)
  rw [← he,cons_val,Multiset.map_cons,hh]
  rfl

theorem last (n : Fin d → ℕ) (ht : T.card = 3) :
    ∃ a b c, FitsList n T [a,b,c] ∧ a ≤ c ∧ b ≤ c := by
  obtain ⟨i,hi,hm⟩ := exists_max_image T n (card_pos.mp (by omega))
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (show (T.erase i).card=2 by
    rw [card_erase_of_mem hi,ht])
  have hu : u ≠ i ∧ u ∈ T := mem_erase.mp (by rw [he];simp)
  have hv : v ≠ i ∧ v ∈ T := mem_erase.mp (by rw [he];simp)
  refine ⟨n u,n v,n i,?_,hm _ hu.2,hm _ hv.2⟩
  refine join_size hu.2 (join_size (mem_erase.mpr ⟨huv.symm,hv.2⟩) ?_)
  have hl : (T.erase u).erase v = {i} := by
    rw [← insert_erase hi,he]
    ext j
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  rw [hl]
  simp [FitsList]

theorem listed (hn : ∀ i, 2 ≤ n i) {l : List ℕ} (he : FitsList n T l)
    (h : a ∈ l) : 2 ≤ a := by
  obtain ⟨i,_,rfl,_⟩ := he.remove h
  exact hn i

theorem triple_top {u : ℕ} (he : FitsList n T [a,b,c])
    (hm : ∀ i ∈ T, n i ≤ u) : c ≤ u := by
  obtain ⟨i,hi,hi',_⟩ := he.remove (show c ∈ [a,b,c] by simp)
  rw [← hi']
  exact hm i hi

theorem triple_size (he : FitsList n T [a,b,c]) : size n T = a*b*c := by
  rw [he.volume]
  simp [mul_assoc]

theorem triple_h (hn : ∀ i, 2 ≤ n i) (he : FitsList n T [a,b,c]) :
    height n T + 3 = a+b+c := by
  have ha := listed hn he (show a ∈ [a,b,c] by simp)
  have hb := listed hn he (show b ∈ [a,b,c] by simp)
  have hc := listed hn he (show c ∈ [a,b,c] by simp)
  rw [he.total]
  simp [len]
  omega

end RankCompetition.TR05.Bundles
