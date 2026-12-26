module

public import RankCompetition.TR05.FanSquare

/-!
At the collision the two neighboring cells have opposite images.
Modulo the radial slots the first derivative therefore loses exactly
one direction. The corner cell detects that direction in the second
derivative.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices

structure Pair (C : Chart K Q) (e f : K) (q : Q)
    (T : (Q → ℝ) →ₗ[ℝ] (B → ℝ)) (g : K → B) : Prop where
  ne : e ≠ f
  top : C.mask q = {e,f}
  inj : Function.Injective g
  base : T (point C C.pivot) = 0
  minus : T (point C (C.site e)) = -delta (g f)
  plus : ∀ i, i ≠ e → T (point C (C.site i)) = delta (g i)
  corner : T (point C q) = delta (g e)
  support : ∀ r, (C.mask r).card ≤ 2 → ∀ b ∉ Set.range g, T (point C r) b = 0

variable {C : Chart K Q} {e f : K} {q : Q}
  {T : (Q → ℝ) →ₗ[ℝ] (B → ℝ)} {g : K → B}

def motion (e f : K) := delta e + delta f

namespace Pair
variable (h : Pair C e f q T g)
include h

theorem kills : T (C.der 0 (motion e f)) = 0 := by
  rw [motion,map_add,map_add,origin_ray,origin_ray,map_sub,map_sub,h.base,h.minus,
    h.plus f h.ne.symm,sub_zero,sub_zero,neg_add_cancel]

theorem sees : T (C.quad 0 (motion e f)) = (2:ℝ) • delta (g e) := by
  rw [motion,square C h.ne h.top,map_smul,Vertices.corner C h.ne h.top,map_add,
    map_sub,map_sub,h.corner,h.minus,h.plus _ h.ne.symm,h.base]
  abel

variable [Fintype K]

theorem axis (v : K → ℝ) :
    T (C.der 0 v) = v e • (-delta (g f)) + ∑ i ∈ univ.erase e, v i • delta (g i) := by
  conv_lhs => rw [unpack v,map_sum,map_sum,← add_sum_erase _ _ (mem_univ e)]
  rw [map_smul,map_smul,origin_ray,map_sub,h.minus,h.base,sub_zero]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,map_smul,origin_ray,map_sub,h.plus i (mem_erase.mp hi).1,h.base,sub_zero]

theorem read (v : K → ℝ) {i : K} (hi : i ≠ e) :
    T (C.der 0 v) (g i) = v i - if i=f then v e else 0 := by
  rw [h.axis,Pi.add_apply,Finset.sum_apply,
    sum_eq_single_of_mem i (mem_erase.mpr ⟨hi,mem_univ i⟩)]
  · by_cases hx : i = f
    · subst i
      simp [at_delta];abel
    simp [hx,off_delta (h.inj.ne hx),at_delta]
  intro j _ hj
  simp [off_delta (h.inj.ne hj.symm)]

theorem along (v : K → ℝ) (he : T (C.der 0 v) = 0) :
    v = v e • motion e f := by
  funext i
  by_cases hi : i=e
  · subst i
    simp [motion,at_delta,off_delta h.ne]
  have hv := h.read v hi
  rw [he,Pi.zero_apply] at hv
  by_cases hx : i=f
  · subst i
    simp [motion,at_delta,off_delta h.ne.symm,eq_of_sub_eq_zero (by simpa using hv.symm : v f-v e=0)]
  simp [motion,off_delta hi,off_delta hx,show v i = 0 by simpa [hx] using hv.symm]

theorem absent (v : K → ℝ) {b : B} (hb : b ∉ Set.range g) :
    T (C.der 0 v) b = 0 := by
  have hz (i) : delta (g i) b = 0 := off_delta fun he => hb ⟨i,he.symm⟩
  simp [h.axis,Finset.sum_apply,hz]

theorem corner_zero (v : K → ℝ) : T (C.der 0 v) (g e) = 0 := by
  rw [h.axis,Pi.add_apply,Finset.sum_apply]
  rw [sum_eq_zero (fun i hi => by
    simp [off_delta (h.inj.ne (mem_erase.mp hi).1.symm)])]
  simp [off_delta (h.inj.ne h.ne)]

end Pair
end Vertices

end RankCompetition.TR05.Fan
