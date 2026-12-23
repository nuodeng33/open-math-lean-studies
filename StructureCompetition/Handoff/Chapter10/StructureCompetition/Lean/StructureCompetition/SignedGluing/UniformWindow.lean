module

public import StructureCompetition.SignedGluing.UniformLipschitz

/-!
# A single constant for normalized pairs and all visible rows

SIGNED-GLUING.md §2. The same bound works on the entire compact
neighborhood of the tests. It is independent of the length of a family.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def controls (x : TrialSpace) :=
  (normalized x,(base x).u,(base x).v,(base x).h,residue (base x),(base x).h⁻¹)

structure Controlled (A : Set TrialSpace) (K : ℝ) : Prop where
  regular : ∀ x ∈ A, window x
  one : 1 ≤ K
  eta : ∀ x ∈ A, |residue (base x)| ≤ K
  inv : ∀ x ∈ A, |(base x).h|⁻¹ ≤ K
  active : ∀ x ∈ A, ∀ v, Active x v →
    ‖v‖ ≤ K ∧ ‖rowsVector (readSquare (base x) v)‖ ≤ K
  pair : ∀ x ∈ A, ∀ y ∈ A, dist (normalized x) (normalized y) ≤ K*dist x y
  diff : ∀ x ∈ A, ∀ y ∈ A, Nearby K (dist x y) (base x) (base y)

variable {x : TrialSpace} {A : Set TrialSpace}

theorem window.controls_smooth (h : window x) : ContDiffAt ℝ 1 controls x :=
  h.normal_smooth.prodMk (h.smooth.u.prodMk (h.smooth.v.prodMk (h.smooth.h.prodMk
    (h.smooth.eta.prodMk (h.smooth.h.inv h.base_h)))))

theorem controlled_exists (hA : IsCompact A) (hw : ∀ x ∈ A, window x) :
    ∃ K, Controlled A K := by
  obtain ⟨L,hL,hl⟩ := uniform_smooth hA (fun x hx => (hw x hx).controls_smooth)
  obtain ⟨M,_,hm⟩ := visible_bound hA hw
  let K := max L M
  have hk : L ≤ K := le_max_left _ _
  have h₁ (x : TrialSpace) (hx : x ∈ A) :
      |residue (base x)| ≤ K ∧ |(base x).h|⁻¹ ≤ K := by
    have ht := (hl x hx).1.trans hk
    simp only [controls,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_inv] at ht
    exact ht.2.2.2.2
  have h₂ (x : TrialSpace) (hx : x ∈ A) (y : TrialSpace) (hy : y ∈ A) :
      dist (normalized x) (normalized y) ≤ K*dist x y ∧ Nearby K (dist x y) (base x) (base y) := by
    have ht := ((hl x hx).2 y hy).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)
    simp only [controls,Prod.dist_eq,max_le_iff,Real.dist_eq] at ht
    obtain ⟨hn,hu,hv,hh,hr,_⟩ := ht
    exact ⟨by simpa only [Prod.dist_eq,max_le_iff] using hn,hu,hv,hh,by rwa [abs_sub_comm]⟩
  refine ⟨K,hw,hL.trans hk,fun x hx => (h₁ x hx).1,fun x hx => (h₁ x hx).2,
    ?_,fun x hx y hy => (h₂ x hx y hy).1,fun x hx y hy => (h₂ x hx y hy).2⟩
  intro x hx v hv
  exact ⟨(hm x hx v hv).1.trans (le_max_right ..),(hm x hx v hv).2.trans (le_max_right ..)⟩

end
end StructureCompetition.SignedGluing
