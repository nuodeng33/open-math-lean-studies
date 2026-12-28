module

public import StructureCompetition.PencilSelection.AtMostOne

/-!
# At most one product line on an arbitrary moving plane

ONE-DIRECTION-SHARED.md §3. Neither moving readout is assumed to be
a product. The conclusion holds on the full real projective line
and includes any unbounded sequences of positions.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {w : FullGauge ℝ} {u v : FullTrace ℝ} {P : Prefix} {A G p q : ℝ[X]}
  {D : Data} {l : Observers} {B : ℕ → Data} {x y : ℕ → ℝ[X]}

theorem DistinctReadings.at_most_one (h : DistinctReadings w u v) {s t : ℝ}
    (hs : (u.combine v 1 s).pass w) (ht : (u.combine v 1 t).pass w) : s=t := by
  have he := h.invertible
  rw [readingMatrix_eq] at he
  apply sample_at_most_one (primary_degree w u v) (secondary_degree w u v) he
  · rw [primary_eval];exact hs.1
  · rw [secondary_eval];exact hs.2
  · rw [primary_eval];exact ht.1
  rw [secondary_eval];exact ht.2

def OneLine (V : Reg) (p q : ℝ[X]) :=
  ∀ a b c d : ℝ, oneProduct V (C a*p+C b*q) → oneProduct V (C c*p+C d*q) → a*d=b*c

theorem product_normalize {V : Reg} {a b : ℝ} (ha : a ≠ 0)
    (h : oneProduct V (C a*p+C b*q)) : oneProduct V (p+C (b/a)*q) := by
  have ht := scale_product h a⁻¹
  rwa [mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul,
    ← mul_assoc,← map_mul,← div_eq_inv_mul] at ht

theorem Scans.leading_zero (h : Scans P D l)
    (ht : DistinctReadings (observingGauge P D l) (observe l p) (observe l q))
    {a b : ℝ} (ha : a=0) (hp : oneProduct D.v (C a*p+C b*q)) : b=0 := by
  by_contra hb
  have hg := scale_product hp b⁻¹
  rw [ha,map_zero,zero_mul,zero_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul] at hg
  exact ht.atInfinity (h.pass hg).1

theorem Scans.one_line (h : Scans P D l)
    (ht : DistinctReadings (observingGauge P D l) (observe l p) (observe l q)) :
    OneLine D.v p q := by
  intro a b c d hp hq
  by_cases ha : a=0
  · rw [ha,h.leading_zero ht ha hp,zero_mul,zero_mul]
  by_cases hc : c=0
  · rw [hc,h.leading_zero ht hc hq,mul_zero,mul_zero]
  have h₁ := h.pass (product_normalize ha hp)
  have h₂ := h.pass (product_normalize hc hq)
  rw [observe_add] at h₁ h₂
  have he := (div_eq_div_iff ha hc).mp (ht.at_most_one h₁ h₂)
  exact (mul_comm a d).trans he.symm

theorem IsolatedPair.nearby (h : IsolatedPair P A G) (hb : AlongPrefix P B)
    (hx : CoeffLimit x A) (hy : CoeffLimit y G) :
    ∀ᶠ n in atTop, OneLine (B n).v (x n) (y n) ∧ ¬oneProduct (B n).v (y n) := by
  obtain ⟨r,l,hr⟩ := hb.observers h.residue
  filter_upwards [hr.moving,hr.persist hx hy (h.separate hr.limit)] with n hs ht
  exact ⟨hs.one_line ht,fun he => ht.atInfinity (hs.pass he).1⟩

end
end StructureCompetition.PencilSelection
