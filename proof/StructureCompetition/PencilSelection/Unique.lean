module

public import StructureCompetition.PencilSelection.Isolation

/-!
# The fifth gate and exclusion of a second independent line

THREE-SHARED.md §§2–3. Every fifth gate converging into W must
converge into the line of A modulo V. For a chosen fifth generator
converging to A, no second product modulo its line can approach G.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

variable {D : Data} {l : Reader} {f g : ℝ[X]} {V4 V5 : ℕ → Reg}
  {B : ℕ → Data} {p q : ℕ → ℝ[X]}

theorem Reads.pivot_zero (h : Reads D l) (hf : oneProduct D.v f) (g : ℝ[X]) :
    (criterion D l f g).eval 0 = 0 := by
  rw [criterion_eval,map_zero,zero_mul,add_zero]
  exact h.vanish hf

theorem scale_product {S : Reg} (h : oneProduct S f) (a : ℝ) : oneProduct S (C a*f) := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  exact ⟨_,mul_C_mem a hx,y,hy,by rw [mul_assoc,← mul_sub]; exact mul_C_mem _ he⟩

theorem fifth_subset (hn : NormalPrefix P V4)
    (h5 : ∀ᶠ n in atTop, Program (V4 n) 1 (V5 n))
    (hm : f ∈ ThreeShared.W) (hf : Approaches V5 f) : f ∈ augment V A := by
  obtain ⟨B,hb,he⟩ := normal_data hn
  obtain ⟨r,l,hr⟩ := hb.readers
  obtain ⟨p,hp,hx⟩ := hf
  have hg : ∀ᶠ n in atTop, oneProduct (B n).v (p n) := by
    filter_upwards [he,h5,hx] with n hu ht hz
    rw [← hu]
    exact gate_product ht hz
  have hs := hr.vanish hp hg
  obtain ⟨a,b,v,hv,rfl⟩ := (mem_plane P).mp hm
  rw [hr.limit.center_gauge,hr.limit.center_trace hv] at hs
  rw [center_zero hs,map_zero,zero_mul,add_zero]
  exact (augment V A).add_mem (old_mem hv) (mul_C_mem a (new_mem _ _))

theorem Chosen.no_second (h : Chosen B p) (hq : CoeffLimit q G) :
    ∀ᶠ n in atTop, ∀ c : ℝ, ¬ oneProduct (B n).v (q n-C c*p n) := by
  obtain ⟨r,l,hr⟩ := h.near.readers
  have hs := hr.criterion_spread h.limit hq
  rw [hr.limit.origin_criterion] at hs
  have hz : ∀ᶠ n in atTop, (criterion (B n) (r n) (p n) (q n)).eval 0 = 0 := by
    filter_upwards [hr.moving,h.real] with n hn hm
    exact hn.pivot_zero hm _
  have hi := (hr.criterion_spread hq h.limit).limit 0
  have hn : (criterion origin l G A).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,criterion_eval,map_zero,zero_mul,add_zero,hr.limit.center_gauge,
      hr.limit.trace_G]
    norm_num [center_formula]
  filter_upwards [isolated hs hz,hi.eventually_ne hn,hr.moving] with n ha hb hc
  intro c he
  by_cases hzero : c = 0
  · rw [hzero,map_zero,zero_mul,sub_zero] at he
    exact hb ((coeff_zero_eq_eval_zero _).trans (hc.pivot_zero he _))
  have ht : -c⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hzero)
  apply ha _ ht
  rw [criterion_eval]
  apply hc.vanish
  have hj := scale_product he (-c⁻¹)
  rwa [mul_sub,← mul_assoc,← map_mul,
    show -c⁻¹*c = -1 by rw [neg_mul,inv_mul_cancel₀ hzero],
    show C (-1:ℝ) = (-1:ℝ[X]) by simp,neg_one_mul,sub_neg_eq_add,add_comm] at hj

end
end StructureCompetition.PencilSelection
