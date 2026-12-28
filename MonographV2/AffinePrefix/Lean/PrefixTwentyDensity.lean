import PrefixTwentyPath
import PrefixTwentyAttain
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
namespace MF25.PrefixTwenty.Data
variable {Θ : Set Parameters}
theorem to_closure (s : Data) (inc : s.θ ∈ Θ) (a : ℝ) (ha : a≠0)
    (m : s.W.Monic) (d : s.W.natDegree=10) (r : s.R.natDegree<10) :
    vector 20 (C a*s.out) ∈ closure (image Θ 2 20) := by
  have hh := s.closure_path (fun t => vector 20 (C a*(s.move t).out)) (s.continuous_out a)
    (S:=image Θ 2 20) (fun t ht => by
      obtain ⟨mg,dg,rg⟩ := s.move_caps m d r t
      obtain ⟨h₁,h₂,h₃⟩ := s.guards t ht
      obtain ⟨mY,dY⟩ := (s.move t).out_degree mg dg rg
      have eq : (s.move t).R=(s.move t).W^2-(s.move t).out := by unfold out;ring
      have root : RootAtInfinity 10 (s.move t).out (s.move t).W :=
        ⟨mg,dg,eq ▸ rg⟩
      obtain ⟨U,p,mem⟩ := (s.move t).exact_generic _ eq root dY mY h₁ h₂ h₃
      exact ⟨_,(natDegree_C_mul ha).trans dY,mul_ne_zero (C_ne_zero.mpr ha) mY.ne_zero,
        ⟨s.θ,inc,U,p,mul_C_mem a mem⟩,rfl⟩)
  simpa [move,out] using hh

/-- Every nonempty prescribed menu, even a single fixed prefix without any
coordinate movement, is dense at degree twenty under the original Program. -/
theorem fixedMenu_dense_twenty (nonempty : Θ.Nonempty) : hasDense Θ 2 20 := by
  obtain ⟨θ,hθ⟩:=nonempty
  intro v hv
  obtain ⟨deg,nz⟩ := polynomial_degree hv
  obtain ⟨mon,md⟩ := monicAt_row (p := polynomial v) deg (by decide)
  obtain ⟨W,root⟩ := root_exists (s:=10) (by decide) mon md
  let s : Data := ⟨θ,W,W^2-monicAt 20 (polynomial v)⟩
  have hh := s.to_closure hθ _ (leadingCoeff_ne_zero.mpr nz) root.monic root.degree root.error
  have eq : s.out=monicAt 20 (polynomial v) := by dsimp only [s,out];ring
  have scale : C (polynomial v).leadingCoeff *s.out=polynomial v := by
    rw [eq,monicAt,show (polynomial v).coeff 20=(polynomial v).leadingCoeff by
      unfold leadingCoeff;rw [deg],←mul_assoc,←map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr nz),map_one,one_mul]
  rwa [scale,show vector 20 (polynomial v)=v from funext (polynomial_coeff v)] at hh
#print axioms fixedMenu_dense_twenty
end MF25.PrefixTwenty.Data
