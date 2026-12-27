module

public import RankCompetition.NR01.CapRemaining
public import RankCompetition.NR01.GaleTenLPProof
public import RankCompetition.NR01.Upper

/-!
At order thirty-nine the remaining choices have three hidden positions. This reduction takes separate hypotheses for the candidate sets, small families and triple certificates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

theorem impossible39 (hc : ∀ i : ℕ, i < 139 → Fast.Certified i)
    (hs : Gone 0 139) (hl : ∀ i : ℕ, i < 139 → Triples.Completed i)
    (h : Factors (slack 39) 10) : False := by
  obtain ⟨i,hi,w,hw,H,hsize,ha,_,hE⟩ := remain39 hc hs h
  exact Triples.complete_excludes (hl i hi) hw hsize ha hE

theorem exact39_of_rows (hc : ∀ i : ℕ, i < 139 → Fast.Certified i)
    (hs : Gone 0 139) (hl : ∀ i : ℕ, i < 139 → Triples.Completed i) : Exact 39 11 := by
  have hx := upper 39 (by decide)
  rw [show prediction 39 = 11 by decide] at hx
  refine ⟨hx,?_⟩
  intro r hr
  by_contra! hh
  exact impossible39 hc hs hl (Factors.pad hr (show r ≤ 10 by omega))

end RankCompetition.NR01.Odd.Ten.Verify
