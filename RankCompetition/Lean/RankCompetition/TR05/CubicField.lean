module

public import RankCompetition.TR05.ColumnMove
public import RankCompetition.TR05.SpanResidual

/-!
If the cubic already lies in the mixed span on an open set, a
suitable change of velocity keeps that span fixed while the base moves.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable {S : Finset P} {i : P}

theorem insert_block (i : P) (z : Nodes P Y K) (w : Duo K) :
    block C S z i w ∈ (columns C S z).range := by
  refine ⟨(Pi.single i w,0),?_⟩
  rw [columns_apply,sum_eq_single i]
  · simp
  · intro j _ h;simp [h]
  · simp

theorem insert_ordinary (j : Y) (z : Nodes P Y K) (w : Tang K) :
    tangent C (z.2 j) w ∈ (columns C S z).range := by
  classical
  refine ⟨(0,Pi.single j w),?_⟩
  simp only [columns_apply,Pi.zero_apply,map_zero,sum_const_zero,zero_add]
  rw [sum_eq_single j]
  · simp
  · intro l _ h;simp [h]
  · simp

theorem adjust (x : Pt K × Pt K) (u : Duo K) (a : Pt K) :
    variation C x u x.2 ((-1/3 : ℝ) • a) =
      doublet C x ((0,u.1.1 • x.2),(0,u.1.2)) +
        (1/3 : ℝ) • ((fun q => 3 * third (C.mask q) x.1 x.2 x.2 u.2.2) -
          C.hess x.1 u.2.2 a) := by
  ext q
  simp only [variation,doublet_apply,tangent_apply,map_smul,zero_smul,zero_add,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hess,dd_linear]
  rw [second_swap _ _ u.1.2,second_swap _ _ a,third_last _ _ x.2 u.2.2]
  ring

variable [Fintype K] [Fintype Q]

def orbit (i : P) (L : Nodes P Y K → (Q → ℝ) →L[ℝ] Weights P Y K)
    (z : Nodes P Y K) : Nodes P Y K :=
  shift i (z.1 i).2 ((-1/3 : ℝ) • ((L z (cubic C (z.1 i))).1 i).2.2)

omit [Fintype K] [Fintype P] [Fintype Y] [DecidableEq P] in
theorem cubic_at_poly (i : P) : PMap (fun z : Nodes P Y K => cubic C (z.1 i)) :=
  (cubic_poly C).comp ((PMap.proj i).comp PMap.fst)

theorem orbit_smooth (i : P) (L : Nodes P Y K → (Q → ℝ) →L[ℝ] Weights P Y K)
    (z : Nodes P Y K) (hl : ContDiffAt ℝ 1 L z) :
    ContDiffAt ℝ 1 (orbit C i L) z := by
  let A : Nodes P Y K × Weights P Y K →ₗ[ℝ] Nodes P Y K :=
    { toFun := fun w => shift i (w.1.1 i).2 ((-1/3 : ℝ) • (w.2.1 i).2.2)
      map_add' := by
        intro u v
        apply Prod.ext
        · funext j
          by_cases h : j = i <;> simp [shift,h,smul_add]
        · simp [shift]
      map_smul' := by
        intro u v
        apply Prod.ext
        · funext j
          by_cases h : j = i <;> simp [shift,h,smul_comm u]
        · simp [shift] }
  have hc := pmap_smooth (cubic_at_poly (Y:=Y) C i)
  exact A.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (contDiffAt_id.prodMk (hl.clm_apply hc.contDiffAt))

theorem orbit_flat (hi : i ∈ S) (z : Nodes P Y K)
    {R : Submodule ℝ (Q → ℝ)} {π : (Q → ℝ) →L[ℝ] R}
    {L : Nodes P Y K → (Q → ℝ) →L[ℝ] Weights P Y K}
    (hs : ∀ᶠ x in 𝓝 z, Split (columns C S) R π L x ∧
      cubic C (x.1 i) ∈ (columns C S x).range) :
    Flat (columns C S) z (orbit C i L z) := by
  let a := L z (cubic C (z.1 i))
  intro u
  have he := residual (columns_poly C S) (cubic_at_poly C i) hs
    (cubic_motion C z i (u.1 i).2.2) (velocity_line C hi z a (u.1 i).2.2)
  refine ⟨_,?_,column_line C hi z u (z.1 i).2 ((-1/3 : ℝ) • (a.1 i).2.2)⟩
  rw [adjust]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ he)
  simpa only [block,ite_eq_left hi] using
    (insert_block C (S:=S) i z ((0,(u.1 i).1.1 • (z.1 i).2),(0,(u.1 i).1.2)))

end RankCompetition.TR05.Confluence
