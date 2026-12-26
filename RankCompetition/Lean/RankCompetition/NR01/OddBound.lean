module

public import RankCompetition.NR01.OddDual
public import RankCompetition.NR01.Upper

/-!
# Unrestricted lower bounds at 75 and 77

The obstruction applies to arbitrary real nonnegative factors, without
assuming simple lifts, generic projections or a particular support pattern.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module
namespace RankCompetition.NR01.Odd

namespace Pair
variable {n : ℕ} [NeZero n] (p : Pair n 11)

theorem dim_at_least_six (hsize : 75 ≤ n) :
    6 ≤ finrank ℝ p.dir := by
  have h3 : 3 ≤ n := by omega
  by_contra! h
  obtain ⟨c, hc, hp, ht⟩ := Slice.exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := ht.embedding hc hp
  have hle := (p.count_le h3).trans (Fintype.card_le_of_embedding e)
  have hu := hc.small_bound (p.no_ray h3) (Fintype.card_fin 11) (by omega)
  omega

theorem saturated (hsize : 77 ≤ n) :
    Slice.Saturated p.dir p.base := by
  have h3 : 3 ≤ n := by omega
  have hsum := p.dimension_sum h3
  have h₁ := p.flip.dim_at_least_six (by omega)
  exact Slice.saturation (p.no_ray h3) p.base_pos (Fintype.card_fin 11)
    (by omega) (hsize.trans (p.count_le h3))

theorem near (hsize : 75 ≤ n) : Slice.Near p.dir p.base := by
  have h3 : 3 ≤ n := by omega
  have hsum := p.dimension_sum h3
  have h₁ := p.flip.dim_at_least_six hsize
  exact Slice.near (p.no_ray h3) p.base_pos (Fintype.card_fin 11)
    (by omega) (hsize.trans (p.count_le h3))

theorem impossible (hn : Odd n) (hsize : 75 ≤ n) : IsEmpty (Pair n 11) := by
  refine ⟨fun q => ?_⟩
  have h3 : 3 ≤ n := by omega
  have hs := q.near hsize
  have ho := q.flip.near hsize
  obtain ⟨M, hspace, hmass⟩ := q.picture h3
  obtain ⟨u, hu, hzero, hm⟩ :=
    hs.sparse (q.no_ray h3) (Fintype.card_fin 11) hn M hsize
  rw [hspace, hmass] at hm
  have heq : 11 + 3 ≤ finrank ℝ q.space + finrank ℝ q.flip.space := by
    rw [← q.mass_dim h3, ← q.flip.mass_dim h3, hs.dim, ho.dim]
  obtain ⟨x, hx⟩ := q.opposite_vertex h3 heq hu hm
  have h := hzero.trans (Finset.card_le_card hx)
  rw [ho.card] at h
  omega

end Pair

/-- Every real nonnegative factorization of the odd regular polygon at
or above 75 vertices has at least twelve terms. -/
theorem odd_lower_twelve {n r : ℕ} (hn : Odd n) (hsize : 75 ≤ n)
    (h : Factors (slack n) r) : 12 ≤ r := by
  by_contra! hlt
  let : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨p⟩ := Pair.of_factors (by omega) (h.pad (s := 11) (by omega))
  exact (Pair.impossible hn hsize).false p

theorem lower_75 {r : ℕ} (h : Factors (slack 75) r) : 12 ≤ r :=
  odd_lower_twelve ⟨37,rfl⟩ le_rfl h

theorem lower_77 {r : ℕ} (h : Factors (slack 77) r) : 12 ≤ r :=
  odd_lower_twelve ⟨38,rfl⟩ (by decide) h

/-- The two remaining values at 77, including the actual upper construction. -/
theorem bounds_77 : Exact 77 12 ∨ Exact 77 13 := by
  have hupper : Factors (slack 77) 13 := by
    have h := upper 77 (by decide)
    rwa [show prediction 77 = 13 by decide] at h
  by_cases h : Factors (slack 77) 12
  · exact Or.inl ⟨h, fun _ hr => lower_77 hr⟩
  · refine Or.inr ⟨hupper, ?_⟩
    intro r hr
    change Factors (slack 77) r at hr
    by_contra! hlt
    exact h (hr.pad (by omega))

theorem bounds_75 : Exact 75 12 ∨ Exact 75 13 := by
  have hupper : Factors (slack 75) 13 := by
    have h := upper 75 (by decide)
    rwa [show prediction 75 = 13 by decide] at h
  by_cases h : Factors (slack 75) 12
  · exact Or.inl ⟨h, fun _ hr => lower_75 hr⟩
  · refine Or.inr ⟨hupper, ?_⟩
    intro r hr
    change Factors (slack 75) r at hr
    by_contra! hlt
    exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
