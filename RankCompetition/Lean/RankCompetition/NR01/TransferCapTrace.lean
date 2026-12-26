module

public import RankCompetition.NR01.TransferSource

/-! Boundary values of the power mean. The proof uses the exact
identity for its `p`-th power before taking limits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology

namespace RankCompetition.NR01.Transfer.Profile

variable {x : ℝ} {n : ℕ} {a b : Profile n} {i : Fin n}

lemma cap_trace (a : Profile n) (s : Smoothing n) {w : ℝ → ℝ}
    (hw : ∀ t, 0 < t → 0 < w t) {A : Fin n → ℝ}
    (h : ∀ j ∈ a.idx, Trace (fun t => a.tent j (x,t) / w t) (A j)) :
    Trace (fun t => a.cap s (x,t)/w t)
      ((1/s.c) * (∑ j ∈ a.idx, A j ^ s.p)^((s.p:ℝ)⁻¹)) := by
  have hs := tendsto_finsetSum a.idx (fun j hj => (h j hj).pow s.p)
  have hq := hs.rpow_const (p := (s.p:ℝ)⁻¹) (Or.inr (by positivity))
  apply (hq.const_mul (1/s.c)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < (x,t).2 := ht
  have hcap := (a.cap_gauge s ht').pos
  have hpos := s.pos
  have hwt := hw t ht
  have he : (∑ j ∈ a.idx, (a.tent j (x,t) / w t)^s.p) =
      (s.c * a.cap s (x,t) / w t)^s.p := by
    simp only [div_pow, ← sum_div]
    rw [show (s.c * a.cap s (x,t))^s.p = powerSum a.idx a.tent s.p (x,t) from
      powerMean_pow a.nonempty (a.tent_gauge ht') s.ne s.pos]
    rfl
  change (1/s.c)*(∑ j ∈ a.idx, (a.tent j (x,t)/w t)^s.p)^((s.p:ℝ)⁻¹) = _
  rw [he, Real.pow_rpow_inv_natCast (div_pos (mul_pos hpos hcap) hwt).le s.ne]
  field_simp

lemma far_ne {c : ℝ} (h : x < left c ∨ right c < x) : delta c x ≠ 0 := by
  rcases h with h | h
  · rw [delta_left h.le]
    exact sub_ne_zero.mpr h.ne
  rw [delta_right h.le]
  exact sub_ne_zero.mpr h.ne'

lemma Live.tent_eq (h : a.Live x i) {t : ℝ} (ht : 0 < t) :
    a.tent i (x,t) = a.ht i := by
  unfold tent branch
  dsimp only
  rw [delta_mid h.2.1.le h.2.2.le, zero_pow (by decide : 2 ≠ 0), add_zero]
  field_simp

lemma Live.cap_trace (h : a.Live x i) (s : Smoothing n) :
    Trace (fun t => a.cap s (x,t)) (a.ht i/s.c) := by
  let A (j : Fin n) := if j = i then a.ht j else 0
  have hu (j) (hj : j ∈ a.idx) : Trace (fun t => a.tent j (x,t) / 1) (A j) := by
    by_cases he : j = i
    · subst j
      simp [A]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h.tent_eq ht).symm
    have hd := far_ne (h.others hj he)
    have ht : Continuous (fun t => a.tent j (x,t)) := by
      unfold tent branch
      dsimp only
      exact (continuous_const.mul (continuous_id.pow 2)).div
        ((continuous_id.pow 2).add continuous_const) (fun _ => by dsimp; positivity)
    have hp : Trace (fun t => a.tent j (x,t)) (a.tent j (x,0)) :=
      ht.continuousAt.continuousWithinAt
    simpa [A, he, tent, branch] using hp
  have hq := Profile.cap_trace a s (w := fun _ => 1) (fun _ _ => zero_lt_one) hu
  have hsum : (∑ j ∈ a.idx, A j ^ s.p) = a.ht i ^ s.p := by
    rw [Finset.sum_eq_single_of_mem i h.1]
    · simp [A]
    intro j _ hj
    simp [A,hj,zero_pow s.ne]
  rw [hsum,Real.pow_rpow_inv_natCast (a.positive _ h.1).le s.ne] at hq
  simpa only [div_one,one_div,inv_mul_eq_div] using hq

lemma Quiet.cap_trace (h : a.Quiet x) (s : Smoothing n) :
    ∃ M : ℝ, 0 < M ∧ Trace (fun t => a.cap s (x,t)/t^2) M := by
  let A := fun j => a.ht j / (delta (a.center j) x)^2
  have hp (j) (hj : j ∈ a.idx) : 0 < A j :=
    div_pos (a.positive _ hj) (sq_pos_of_ne_zero (far_ne (h j hj)))
  have hq (j) (hj : j ∈ a.idx) : Trace (fun t => a.tent j (x,t)/t^2) (A j) := by
    have hd := far_ne (h j hj)
    have he : Trace (fun t => a.ht j / (t^2 + (delta (a.center j) x)^2)) (A j) := by
      have hg : Continuous (fun t : ℝ => a.ht j / (t^2 + (delta (a.center j) x)^2)) :=
        continuous_const.div ((continuous_id.pow 2).add continuous_const)
          (fun _ => by dsimp; positivity)
      have hs := hg.continuousAt (x := 0) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [A, zero_pow (by decide : 2 ≠ 0),zero_add] using! hs
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    unfold tent branch
    dsimp only
    field_simp
  refine ⟨_,?_,Profile.cap_trace a s (w := fun t => t^2) (fun _ ht => by positivity) hq⟩
  exact mul_pos (one_div_pos.mpr s.pos)
    (Real.rpow_pos_of_pos (sum_pos (fun j hj => pow_pos (hp j hj) s.p) a.nonempty) _)

lemma Live.opposite_cap (h : a.Live x i) (hb : a.admissible b) (s : Smoothing n)
    {t : ℝ} (ht : 0 < t) : a.ht i * (b.cap s (x,t) / t^2) ≤ 1 := by
  have hp := a.positive _ h.1
  have hz : 0 < (x,t).2 := ht
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, mul_comm]
  apply (le_div_iff₀ hp).mp
  apply b.cap_upper s hz
  intro j hj
  rw [le_div_iff₀ hp,mul_comm,← h.tent_eq ht]
  exact branch_product hz (hb i h.1 j hj)

end RankCompetition.NR01.Transfer.Profile
