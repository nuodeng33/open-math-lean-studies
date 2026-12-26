module

public import RankCompetition.NR01.TransferNineOmissions
public import RankCompetition.NR01.TransferNineBarrier

/-! Exact nonnegative rank at order 29. Every hypothetical
nine-term factorization would yield a clean normalized simplex.
Its four omitted labels obstruct propagation along the faces
of the lift, including the possible unselected vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd

open Slice

theorem lower_odd_nine {n r : ℕ} (hn : 29 ≤ n) (ho : Odd n)
    (h : Factors (slack n) r) : 10 ≤ r := by
  by_contra! hr
  let _ : NeZero n := ⟨ho.pos.ne'⟩
  have h3 : 3 ≤ n := by omega
  obtain ⟨p⟩ := Pair.of_factors h3 (h.pad (s := 9) (by omega))
  have hf := p.nine_full hn
  let F : NineSlice p.dir p.base :=
    ⟨hf,p.no_ray h3,Fintype.card_fin 9,fun x => Classical.choice (hf.stars (p.no_ray h3) x)⟩
  obtain ⟨M,hx,hm,hc⟩ := p.nine_picture F hn
  obtain ⟨P,hP⟩ := F.clean M hn
  obtain ⟨hu,hL⟩ := p.nine_normal hn ho M hx hm P hP
  obtain ⟨y,hy⟩ := p.nine_two hn hL
  obtain ⟨z,hz⟩ := F.exception M hn
  have ht := P.nine_consecutive M F hn hc hP hu
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hL)
  refine F.no_block (L := P.L) (y := y) (x := P.v i) ho.pos hc hz ?_
    ⟨P,rfl,hu,fun j hj => (hP j hj).1,ht,i,hi,rfl⟩
  have he : (instDecidableEqFin 9 : DecidableEq (Fin 9)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [he] at hy
  exact hy

theorem lower_29 {r : ℕ} (h : Factors (slack 29) r) : 10 ≤ r :=
  lower_odd_nine le_rfl ⟨14,rfl⟩ h

theorem exact_29 : Exact 29 10 := by
  have h := upper 29 (by decide)
  rw [show prediction 29 = 10 by decide] at h
  exact ⟨h,fun _ h => lower_29 h⟩

end RankCompetition.NR01.Odd
