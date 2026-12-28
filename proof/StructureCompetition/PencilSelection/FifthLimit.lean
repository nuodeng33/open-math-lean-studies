module

public import StructureCompetition.PencilSelection.IsolatedPair

/-!
# All limiting readouts of the fifth gate in the candidate plane

ONE-DIRECTION-SHARED.md §3. Test every fixed scalar multiple of a
converging output. At the limit this normalizes the first nonzero
coefficient in the plane, including the separate case at infinity.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {B : ℕ → Data} {l : Observers} {A G f : ℝ[X]} {p : ℕ → ℝ[X]}
  {V4 V5 : ℕ → Reg}

theorem IsolatedPair.limit_line (h : IsolatedPair P A G) (hl : Scans P (reference P) l)
    (hf : f ∈ P.plane A G)
    (ht : ∀ c : ℝ, (observe l (C c*f)).pass (observingGauge P (reference P) l)) :
    f ∈ augment P.V A := by
  obtain ⟨a,b,v,hv,rfl⟩ := (mem_plane P).mp hf
  have hh := h.separate hl
  have he : b=0 := by
    by_contra hn
    by_cases ha : a = 0
    · have hs := ht b⁻¹
      have hr : C b⁻¹*(v+C a*A+C b*G)-G ∈ (reference P).v := by
        rw [reference_v,ha,map_zero,zero_mul,add_zero,mul_add,← mul_assoc,← map_mul,
          inv_mul_cancel₀ hn,map_one,one_mul,add_sub_cancel_right]
        exact mul_C_mem _ hv
      rw [hl.eq hr] at hs
      exact hh.atInfinity hs.1
    have hs := ht a⁻¹
    have hr : C a⁻¹*(v+C a*A+C b*G)-(A+C (a⁻¹*b)*G) ∈ (reference P).v := by
      rw [reference_v,mul_add,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,
        map_one,one_mul,← mul_assoc,← map_mul,add_assoc,add_sub_cancel_right]
      exact mul_C_mem _ hv
    rw [hl.eq hr,observe_add] at hs
    have hp := hl.pass (p := A) (by rw [reference_v];exact h.head)
    exact mul_ne_zero (inv_ne_zero ha) hn (hh.finite hp hs)
  rw [he,map_zero,zero_mul,add_zero]
  exact (augment P.V A).add_mem (old_mem hv) (mul_C_mem _ (new_mem _ _))

theorem IsolatedPair.limit_product (h : IsolatedPair P A G) (hb : AlongPrefix P B)
    (hf : f ∈ P.plane A G) (hp : CoeffLimit p f)
    (hm : ∀ᶠ n in atTop, oneProduct (B n).v (p n)) : f ∈ augment P.V A := by
  obtain ⟨r,l,hr⟩ := hb.observers h.residue
  refine h.limit_line hr.limit hf fun c => ?_
  exact hr.pass (hp.C_mul tendsto_const_nhds) (hm.mono fun _ ht => scale_product ht c)

theorem IsolatedPair.fifth_subset (h : IsolatedPair P A G) (hn : NormalPrefix P V4)
    (h5 : ∀ᶠ n in atTop, Program (V4 n) 1 (V5 n))
    (hm : f ∈ P.plane A G) (hf : Approaches V5 f) : f ∈ augment P.V A := by
  obtain ⟨B,hb,he⟩ := hn.along
  obtain ⟨p,hp,hx⟩ := hf
  refine h.limit_product hb hm hp ?_
  filter_upwards [he,h5,hx] with n hu ht hz
  rw [← hu]
  exact gate_product ht hz

end
end StructureCompetition.PencilSelection
