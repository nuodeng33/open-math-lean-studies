module

public import RankCompetition.NR01.TransferWedgeRuns

/-! A lower bound in the original model. Choose a row using
each live label. Repeated positive runs of that column-factor
coordinate require distinct large overlaps seen from that row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open RankCompetition.NR01.Odd Odd.Gon Feedback

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

lemma beginnings_cover (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) :
    n ≤ ∑ k, (beginnings (v k)).card := by
  have hsub : univ ⊆ univ.biUnion (fun k => beginnings (v k)) := by
    intro j _
    have hd : after j ≠ j := by
      unfold after
      split <;> simp only [Ne,Fin.ext_iff] <;> omega
    obtain ⟨k,hk,he'⟩ := not_subset.mp
      (show ¬colSupp v (after j) ⊆ colSupp v j from
        fun h => hd (support_separation hn hu hv he h))
    have hz : v k j = 0 := by simpa [colSupp] using he'
    have hp : 0 < v k (after j) :=
      (hv _ _).lt_of_ne (Ne.symm (mem_filter.mp hk).2)
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hz,hp⟩⟩
  simpa only [card_univ,Fintype.card_fin] using ((card_le_card hsub).trans card_biUnion_le)

theorem pressure (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (f : Fin r → Fin n) (hf : ∀ k, 0 < u (f k) k) :
    n ≤ r + ∑ k, (costly u v (f k) k).card := by
  have ht (k) : (beginnings (v k)).card ≤ (costly u v (f k) k).card + 1 := by
    have hz : v k (f k) = 0 :=
      (mul_eq_zero.mp (zero_atom hu hv he _ _ (by simp [(incident_angles (f k) (f k)).2]) k)).resolve_left
        (hf k).ne'
    exact return_count (hv k) hz (fun _ _ => gap hn hu hv he (hf k))
  have hh := (beginnings_cover hn hu hv he).trans (sum_le_sum (fun k _ => ht k))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,add_comm] at hh
  exact hh

def sparseMark (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ) (i : Fin n) (k : Fin r) :=
  ∀ j, enters (v k) j ∨ leaves (v k) j → (slots u v i j).card ≤ 2

theorem sparse_lower (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (h : ∀ k, ∃ i, 0 < u i k ∧ sparseMark u v i k) : n ≤ r := by
  choose f hf hs using h
  have ht (k) : costly u v (f k) k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    exact (hs k _ h₁).not_gt h₂
  simpa only [ht,card_empty,sum_const_zero,add_zero] using pressure hn hu hv he f hf

theorem forced_overlap (hn : 3 ≤ n) (p : Pair n r) (hr : r < n) :
    ∃ k, ∀ i, 0 < p.U i.rev k → ∃ j,
      (enters (fun x => p.H x k) j ∨ leaves (fun x => p.H x k) j) ∧
      3 ≤ (slots (fun x => p.U x.rev) (fun t y => p.H y t) i j).card := by
  by_contra! hc
  apply hr.not_ge
  apply sparse_lower (u := fun x => p.U x.rev) (v := fun t y => p.H y t) hn
    (fun _ _ => p.u_nn _ _) (fun _ _ => p.h_nn _ _)
  · intro i j
    rw [p.prod,← rev_entry,Fin.rev_rev]
  intro k
  obtain ⟨i,hi,h⟩ := hc k
  exact ⟨i,hi,fun j hj => Nat.le_of_lt_succ (h j hj)⟩

end RankCompetition.NR01.Transfer.Wedge
