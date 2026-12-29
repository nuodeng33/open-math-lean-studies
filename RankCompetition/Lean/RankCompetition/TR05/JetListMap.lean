module

public import RankCompetition.TR05.JetJoint
public import RankCompetition.TR05.JetRowMatrix

/-!
A polynomial matrix for arbitrary joint profiles of value and angular coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} [DecidableEq K] [Fintype I] [Fintype K]
    (H : Chart K Q) (q l : I → ℕ)

abbrev colIndex (K : Type) (q l : I → ℕ) :=
  Σ i, Σ k : Option K, Fin (lengths K (q i) (l i) k)

def readColumn (p : I → K → ℝ[X]) (z : colIndex K q l) :=
  term (tracks H (p z.1) z.2.1) z.2.2.val

def listMap (p : I → K → ℝ[X]) := Fintype.linearCombination ℝ (readColumn H q l p)

theorem listMap_range (p : I → K → ℝ[X]) :
    (listMap H q l p).range = pool H q l p := by
  rw [listMap,Fintype.range_linearCombination]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i,⟨_|k,j⟩⟩,rfl⟩
    · exact pool_in H q l p i (window_base _ _ _ _ _ j.isLt)
    exact pool_in H q l p i (window_angle _ _ _ _ _ k j.isLt)
  refine iSup_le fun i => window_le _ _ _ _ _ bot_le ?_ ?_
  · intro j hj
    exact Submodule.subset_span ⟨⟨i,none,j,hj⟩,rfl⟩
  intro k j hj
  exact Submodule.subset_span ⟨⟨i,some k,j,hj⟩,rfl⟩

theorem listMap_poly [Fintype Q] (b : I → ℕ) :
    ∀ v, PMap (fun x => listMap H q l (unpack b x) v) := by
  have he (i : I) (s : Finset K) (j : ℕ) :
      IsPoly (fun x : Data b K => (item s (x i)).coeff j) :=
    (item_family (b:=b) i s).polynomial PMap.id (fun _ => lcoeff ℝ j)
      (fun _ => IsPoly.const _)
  have hi (z : colIndex K q l) :
      PMap (fun x => readColumn H q l (unpack b x) z) := by
    apply poly_pi
    intro v
    obtain ⟨i,⟨_|k,j⟩⟩ := z
    · exact he i _ _
    simp only [readColumn,tracks,term,anglePoly]
    by_cases h : k ∈ H.mask v
    · simp only [ite_eq_left h]
      exact he i _ j.val
    simp only [ite_eq_right h]
    exact IsPoly.const _
  intro v
  exact PMap.sum _ (z:=fun i x => v i • readColumn H q l (unpack b x) i)
    (fun i _ => PMap.smul (.const _) (hi i))

end RankCompetition.TR05.Jet
