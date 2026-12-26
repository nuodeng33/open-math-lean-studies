module

public import RankCompetition.NR01.TransferArcSites

/-! Gaps in the two linear orders give the same slack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n t : ℕ} {p : Cell n}

lemma bounds (p : Cell n) : lowerSite p < upperSite p ∧ upperSite p < 2*n := by
  unfold lowerSite upperSite
  omega

lemma gaps (ht : t < 2*n) :
    last t p - first t p = upperSite p - lowerSite p ∨
    last t p - first t p = 2*n-(upperSite p-lowerSite p) :=
  shift_gap ht (bounds p).2 (bounds p).1

lemma gap_size (hn : 3 ≤ n) (ht : t < 2*n) (hp : 0 < slack n p.1 p.2) :
    first t p + 3 ≤ last t p ∧ last t p ≤ first t p + (2*n-3) ∧
    first t p % 2 ≠ last t p % 2 := by
  have hi : ¬incident p.1 p.2 := fun h => hp.ne' ((zero_iff hn _ _).mpr h)
  have hh := gaps (p := p) ht
  unfold lowerSite upperSite incident at *
  omega

lemma raw_angle (p : Cell n) :
    slack n p.1 p.2 = cos (theta n)-cos (angle n (lowerSite p) (upperSite p)) := by
  rw [slack_eq]
  unfold lowerSite upperSite angle theta
  rcases le_total (2*p.1.val+1) (2*p.2.val) with h|h
  · rw [min_eq_left h,max_eq_right h]
    push_cast
    rw [← cos_neg ((2*(p.1.val:ℝ)+1-2*p.2.val)*π/n)]
    congr 2
    ring
  rw [min_eq_right h,max_eq_left h]
  push_cast
  congr 2
  ring

lemma site_angle (hn : 3 ≤ n) (ht : t < 2*n) (hp : 0 < slack n p.1 p.2) :
    slack n p.1 p.2 = cos (theta n)-cos (angle n (first t p) (last t p)) := by
  have hs := (gap_size hn ht hp).1
  have hu := (bounds p).1
  rw [raw_angle]
  rcases gaps (p := p) ht with h|h
  · have he : (last t p:ℝ)-(first t p:ℝ) = (upperSite p:ℝ)-(lowerSite p:ℝ) := by
      have e : (last t p:ℝ) + lowerSite p = upperSite p + (first t p : ℝ) := by
        exact_mod_cast (show last t p + lowerSite p = upperSite p + first t p by omega)
      linarith
    rw [angle,angle,he]
  have hw := (bounds p).2
  have he : (last t p:ℝ) + upperSite p = 2*(n:ℝ) + first t p + lowerSite p := by
    exact_mod_cast (show last t p + upperSite p = 2*n + first t p + lowerSite p by omega)
  have hg : angle n (first t p) (last t p) =
      2*π - angle n (lowerSite p) (upperSite p) := by
    unfold angle
    linear_combination theta n*he + 2 * full_turn (by omega : 0 < n)
  rw [hg,cos_two_pi_sub]

variable {T : Finset (Cell n)} {u v : Fin n → ℝ}

lemma arrows_assign (ho : Odd n) (hn : 3 ≤ n) (ht : t < 2*n)
    (hs : T ⊆ tight u v) : ∃ w, Band n (arrows T t) w ∧
    ∀ p : Cell n, w (first t p)*w (last t p) = u p.1 * v p.2 := by
  obtain ⟨w,hw⟩ := assign ht u v
  refine ⟨w,⟨hn,?_,?_,?_⟩,hw⟩
  · rintro x y ⟨p,hp,rfl,rfl⟩
    exact (gap_size hn ht (mem_filter.mp (hs hp)).2.1).1
  · rintro x y ⟨p,hp,rfl,rfl⟩
    obtain ⟨hp,he⟩ := (mem_filter.mp (hs hp)).2
    rwa [hw,he]
  rintro x y ⟨p,hp,rfl,rfl⟩
  obtain ⟨hp,he⟩ := (mem_filter.mp (hs hp)).2
  rw [hw,he]
  exact ratio.entry ho hn (site_angle hn ht hp)

lemma arrows_band (ho : Odd n) (hn : 3 ≤ n) (ht : t < 2*n)
    (hs : T ⊆ tight u v) : ∃ w, Band n (arrows T t) w := by
  obtain ⟨w,hw,_⟩ := arrows_assign ho hn ht hs
  exact ⟨w,hw⟩

end RankCompetition.NR01.Transfer.Arc
