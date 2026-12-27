module

public import RankCompetition.NR01.CapValidation
public import RankCompetition.NR01.CapRemaining
public import RankCompetition.NR01.Upper

/-!
Apply a complete interval of certificates to the original nonnegative factorization, with explicit premises for each roster.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

variable {p lo hi k : ℕ}

def Rows42 (lo hi : ℕ) := ∀ p : ℕ, lo ≤ p → p < hi → CompleteBand p (blocks p 42)

theorem Rows42.single (h : CompleteBand p (blocks p 42)) : Rows42 p (p+1) := by
  intro i hi hj
  obtain rfl : i = p := by omega
  exact h

theorem Rows42.merge (a : Rows42 lo k) (b : Rows42 k hi) : Rows42 lo hi :=
  fun i hl hr => (lt_or_ge i k).elim (fun ht => a i hl ht) fun ht => b i ht hr

theorem impossible40 (hc : ∀ i : ℕ, i < 139 → Fast.Certified i)
    (hs : Gone 0 139) (hz : Rows42 0 139) (h : Factors (slack 40) 10) : False := by
  obtain ⟨i,hi,w,hw,H,u,hsize,ha,hh,hE⟩ := remain40 hc hs h
  exact (hz i (Nat.zero_le _) hi).valid w hw hsize ha H u hh hE

theorem exact40_of_rows (hc : ∀ i : ℕ, i < 139 → Fast.Certified i)
    (hs : Gone 0 139) (hz : Rows42 0 139) : Exact 40 11 := by
  have hx := upper 40 (by decide)
  rw [show prediction 40 = 11 by decide] at hx
  refine ⟨hx,?_⟩
  intro r hr
  by_contra! hh
  exact impossible40 hc hs hz (Factors.pad hr (show r ≤ 10 by omega))

end RankCompetition.NR01.Odd.Ten.Verify
