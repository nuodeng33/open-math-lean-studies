module

public import RankCompetition.NR01.TransferDisjointSupport
public import RankCompetition.NR01.TransferFree

/-! A necessary condition on every lower-rank side of a real
factorization below prediction. Even if different representatives are
chosen in the fibers, some pair of supports cannot be separated. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

def Overlap (F : Fin n → Fin r → ℝ) :=
  ∃ x y, x ≠ y ∧ ∀ i j, F x i ≠ 0 → F y j ≠ 0 → ∃ z, F z i ≠ 0 ∧ F z j ≠ 0

lemma overlap_of_small (F : Fin n → Fin r → ℝ) (hn : 3 ≤ n) (hr : r < prediction n)
    (hs : 2 * dim F univ ≤ r + 3) (hnz : ∀ i, F i ≠ 0) : Overlap F := by
  have h : ¬ distinguishes F := by
    intro h
    have hb := h.bound hnz (by simpa using hs)
    rw [Fintype.card_fin,Fintype.card_fin] at hb
    exact hr.not_ge (prediction_of_capacity hn hb)
  unfold distinguishes separate at h
  push Not at h
  simpa [Overlap] using h

lemma factor_dim (p : Pair n r) : dim p.H univ = finrank ℝ p.space := by
  have hh : p.H '' (↑(univ : Finset (Fin n)) : Set (Fin n)) = Set.range p.H := by
    ext v
    simp
  rw [dim,hull,hh]
  rfl

variable [NeZero n] {p : Pair n r}

lemma nonzero_column (p : Pair n r) (hn : 3 ≤ n) (i) : p.H i ≠ 0 := by
  intro h
  have he := p.mass_H hn i
  rw [h,map_zero] at he
  exact zero_ne_one he

theorem lower_small (p : Pair n r) (hn : 3 ≤ n)
    (hs : 2 * finrank ℝ p.space ≤ r + 3)
    (h : distinguishes p.H) : prediction n ≤ r := by
  have hb := h.bound (nonzero_column p hn) (by rw [factor_dim,Fintype.card_fin];exact hs)
  rw [Fintype.card_fin,Fintype.card_fin] at hb
  exact prediction_of_capacity hn hb

theorem necessary_overlap (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n)
    (hs : 2 * finrank ℝ p.space ≤ r + 3) :
    Overlap p.H ∧ ∀ e : Fin n → LiftVertices p, Overlap (fun j => (e j).val) := by
  refine ⟨overlap_of_small _ hn hr (by rw [factor_dim];exact hs) (nonzero_column p hn),?_⟩
  intro e
  let F := fun j => (e j).val
  have he (j) := (p.normalized hn _).mp (e j).property.1.1
  have hsub : hull F univ ≤ p.space := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    exact (he j).1
  have hdim : dim F univ ≤ finrank ℝ p.space := Submodule.finrank_mono hsub
  apply overlap_of_small F hn hr (by omega)
  intro i hi
  have hm : p.mass (F i) = 1 := (he i).2
  rw [hi,map_zero] at hm
  exact zero_ne_one hm

theorem small_side (hn : 3 ≤ n) (hr : r < prediction n) (h : Factors (slack n) r) :
    ∃ p : Pair n r, 2 * finrank ℝ p.space ≤ r + 3 ∧ Overlap p.H ∧
      ∀ e : Fin n → LiftVertices p, Overlap (fun j => (e j).val) := by
  obtain ⟨p,hp⟩ : ∃ p : Pair n r, 2 * finrank ℝ p.space ≤ r + 3 := by
    obtain ⟨p⟩ := Pair.of_factors hn h
    by_cases he : 2 * finrank ℝ p.space ≤ r + 3
    · exact ⟨p,he⟩
    have := p.row_rank_sum
    exact ⟨p.flip,by omega⟩
  exact ⟨p,hp,necessary_overlap p hn hr hp⟩

end RankCompetition.NR01.Transfer.SpanCuts
