module

public import RankCompetition.TR05.GroupBlock
public import RankCompetition.TR05.Confluent

/-!
Finite affine points indexed by the masks already span the full
ambient space. This triangular basis also works when the factors
have different cardinalities.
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

open Chart
variable (C : Chart K Q)

def lift (q : Q) (i : K) : ℝ := if i ∈ C.mask q then 1 else 0
def point (q : Q) := C.val (lift C q)

theorem spans [Fintype Q] : Submodule.span ℝ (Set.range (point C)) = ⊤ := by
  let P := Submodule.span ℝ (Set.range (point C))
  have H (q : Q) : Pi.single q (1:ℝ) ∈ P := by
    induction q using WellFounded.induction (measure (fun q => (C.mask q).card)).wf with
    | h q ih =>
      let x (i : K) := if i ∈ C.mask q then (1:ℝ) else 0
      let s := univ.filter fun l => C.mask l ⊆ C.mask q
      have he : C.val x = ∑ l ∈ s, Pi.single l (1:ℝ) := by
        ext l
        simp only [Chart.val,Chart.m,x,prod_ite_zero,prod_const_one,Finset.sum_apply,Pi.single_apply]
        simp [s,subset_iff]
      have hm : C.val x ∈ P := Submodule.subset_span (show C.val x ∈ Set.range (point C) from ⟨q,rfl⟩)
      rw [he,← add_sum_erase _ _ (show q ∈ s by simp [s])] at hm
      refine (P.add_mem_iff_left (P.sum_mem ?_)).mp hm
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
      apply ih i
      exact card_lt_card (ssubset_of_subset_of_ne (mem_filter.mp h₂).2 (C.inj.ne h₁))
  apply Submodule.eq_top_iff'.mpr
  intro y
  have he : y = ∑ i, y i • Pi.single i 1 := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact P.sum_mem (fun i _ => P.smul_mem _ (H i))

variable [Fintype Q]

def basis : Module.Basis Q ℝ (Q → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank (point C) (spans C).ge (finrank_pi ℝ).symm

@[simp] theorem basis_point (q : Q) : basis C q = point C q := by simp [basis]

variable {W : Type} [AddCommGroup W] [Module ℝ W]

def extend (f : Q → W) : (Q → ℝ) →ₗ[ℝ] W := (basis C).constr ℝ f

@[simp] theorem extend_apply (f : Q → W) (q : Q) :
    extend C f (point C q) = f q := by
  rw [← basis_point C q,extend,Module.Basis.constr_basis]

end Vertices

end RankCompetition.TR05.Fan
