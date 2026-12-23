module

public import StructureCompetition.BinaryForms.EdgeGrid

/-! For every subdivision count there are disjoint samples whose slopes sum to at most n times the number of missing arcs. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : ℕ → ℂ}
variable {B : ℂ → ℂ}

structure SlopeSamples {ι : Type*} (D : ℕ) (B : ℂ → ℂ) (T : Finset ι)
    (L s k : ι → ℝ) : Prop extends PackedIntervals D T L where
  inside : ∀ i∈T, s i∈Ioo (L i) (L i+step D)
  slope : ∀ i∈T, EdgeSlope B (s i) (k i)

theorem CriticalFrame.sample_total (h : CriticalFrame d P b S)
    (hd : 0<d) (hn : 0<n)
    (a : ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ → ℝ)
    (he : ∀ u∈fullArcs d P b S, LiftedArc d B u.1 u.2 (a u) (φ u)) :
    let U := fullArcs d P b S
    ∑ z∈U ×ˢ Finset.range n, edgeRate z.1.1 z.1.2 (φ z.1) d n (a z.1) z.2 ≤
      (d-(U.card:ℝ))*n := by
  let U := fullArcs d P b S
  have hv : (∑ u∈U, (u.2-u.1))/step (d*n)≤d*(n:ℝ) := by
    rw [div_le_iff₀ (step_positive (Nat.mul_pos hd hn)),←Nat.cast_mul,turns (Nat.mul_pos hd hn)]
    exact h.length_bound
  have hs (u) (hu : u∈U) := (he u hu).rate_sum hd hn (h.arc hu).lt
  dsimp only
  rw [Finset.sum_product,Finset.sum_congr rfl hs,Finset.sum_sub_distrib,←Finset.sum_div,
    Finset.sum_const,nsmul_eq_mul,sub_mul]
  exact sub_le_sub hv le_rfl

theorem CriticalFrame.grid_samples (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hb : ClosedRatio d (diskPolynomial d A) B) (hn : 0<n) :
    let U := fullArcs d P b S
    let T := U ×ˢ Finset.range n
    ∃ L s k, SlopeSamples (d*n) B T L s k ∧ ∑ i∈T, k i≤(d-(U.card:ℝ))*n := by
  choose! a φ he using fun u (hu : u∈fullArcs d P b S) => (h.arc hu).lift ha hb
  let U := fullArcs d P b S
  let T := U ×ˢ Finset.range n
  let L (z : (ℝ × ℝ) × ℕ) := edgeTick d n (a z.1) z.2
  let k (z : (ℝ × ℝ) × ℕ) := edgeRate z.1.1 z.1.2 (φ z.1) d n (a z.1) z.2
  have hs (z) (hz : z∈T) : ∃ t∈Ioo (L z) (L z+step (d*n)), EdgeSlope B t (k z) := by
    obtain ⟨hu,hj⟩ := Finset.mem_product.mp hz
    have hh := (he _ hu).sample_rate ha hb (h.arc hu) hn (Finset.mem_range.mp hj)
    rw [edge_succ] at hh
    exact hh
  choose! s hi hv using hs
  exact ⟨L,s,k,⟨h.grid hb hn a φ he,hi,hv⟩,h.sample_total hb.data.positive hn a φ he⟩

end
end StructureCompetition.BinaryForms
