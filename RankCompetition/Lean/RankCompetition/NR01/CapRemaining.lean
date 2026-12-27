module

public import RankCompetition.NR01.CapAccumulate
public import RankCompetition.NR01.TransferTenCoverage

/-!
Conditional removal of the entire forty-vertex case for both orders. Only the coverage checks and the finite conflict checks enter as inputs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Slice

/-- No assumption is made here about the geometry of any cut in the
table. Coverage of actual cuts, together with the two forty-vertex
tests, forces every ten-term realization into the larger case. -/
theorem remain39 (hc : ∀ i : ℕ, i < 139 → Fast.Certified i)
    (hs : Gone 0 139) (h : Factors (slack 39) 10) :
    ∃ p < 139, ∃ w ∈ candidates p 42, ∃ H : Family,
      (maskSets p w).card = 42 ∧ Frame (maskSets p w) ∧ H.card = 3 ∧ Rules39 (maskSets p w) H := by
  obtain ⟨C⟩ := scene (by decide : 39 ≤ 39) h
  obtain ⟨π,p,w,hp,hw,he⟩ := candidates_of_certified hc C.generic C.pos C.no_ray C.dim C.enough
  obtain ⟨H,hH⟩ := C.rules39 π fun i => (by decide : 12 ≤ 14).trans
    (large C.generic C.pos C.no_ray C.dim C.enough i)
  have hf : Frame (maskSets p w) := he ▸ frame C π
  have hsz : (maskSets p w).card = Fintype.card C.Pt := by rw [← he];exact C.family_size π
  rw [he] at hH
  rcases (counts C.generic C.no_ray C.dim C.enough).2 with h40|h42
  · exact ((hs p (Nat.zero_le _) hp).1 w (h40.1 ▸ hw) (hsz.trans h40.1) hf H hH).elim
  have hq := hsz.trans h42.1
  refine ⟨p,hp,w,h42.1 ▸ hw,H,hq,hf,?_,hH⟩
  have ht := hH.size
  omega

theorem remain40 (hc : ∀ i : ℕ, i < 139 → Fast.Certified i)
    (hs : Gone 0 139) (h : Factors (slack 40) 10) :
    ∃ p < 139, ∃ w ∈ candidates p 42, ∃ (H : Family) (u : Face → Fin 40),
      (maskSets p w).card = 42 ∧ Frame (maskSets p w) ∧ H.card = 2 ∧
      Forty.Evidence (maskSets p w) H u := by
  obtain ⟨C⟩ := scene (by decide : 39 ≤ 40) h
  have hn := (by decide : 39 ≤ 40).trans C.enough
  obtain ⟨π,p,w,hp,hw,he⟩ := candidates_of_certified hc C.generic C.pos C.no_ray C.dim hn
  obtain ⟨H,u,hH⟩ := C.rules40 π fun i => (by decide : 12 ≤ 14).trans
    (large C.generic C.pos C.no_ray C.dim hn i)
  have hf : Frame (maskSets p w) := he ▸ frame C π
  have hsz : (maskSets p w).card = Fintype.card C.Pt := by rw [← he];exact C.family_size π
  rw [he] at hH
  rcases (counts C.generic C.no_ray C.dim hn).2 with h40|h42
  · exact ((hs p (Nat.zero_le _) hp).2 w (h40.1 ▸ hw) (hsz.trans h40.1) hf H hH.toBasic40).elim
  have hq := hsz.trans h42.1
  refine ⟨p,hp,w,h42.1 ▸ hw,H,u,hq,hf,?_,hH⟩
  have ht := hH.size
  omega

end RankCompetition.NR01.Odd.Ten.Verify
