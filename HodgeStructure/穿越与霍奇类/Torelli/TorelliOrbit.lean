import TorelliPaths
noncomputable section
namespace Torelli
open Module LinearMap Submodule

variable {P V : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup V] [Module ℚ V]

variable {ι : Type*} {v : ι → V} {φ : ι → Module.Dual ℚ V}
  {R : Submodule ℚ (P →ₗ[ℚ] V)}

/-- All rows obtained by pairing a translation with a sphere. -/
def coordinates (φ : ι → Module.Dual ℚ V) (R : Submodule ℚ (P →ₗ[ℚ] V)) :
    Set (Module.Dual ℚ P) := {f | ∃ i a, a ∈ R ∧ f = (φ i).comp a}

theorem full_rows [Module.Finite ℚ P]
    (hp : ∀ y : V, (∀ i, φ i y = 0) → y = 0)
    (hR : ∀ x : P, (∀ a ∈ R, a x = 0) → x = 0) (f : Module.Dual ℚ P) :
    f ∈ Submodule.span ℚ (coordinates φ R) := by
  by_contra hf
  obtain ⟨l,hl,hn⟩ := separate hf
  let x := (Module.evalEquiv ℚ P).symm l
  have h : x = 0 := by
    apply hR
    intro a ha
    apply hp
    intro i
    have he : (φ i).comp a ∈ Submodule.span ℚ (coordinates φ R) :=
      Submodule.subset_span ⟨i,a,ha,rfl⟩
    change ((φ i).comp a) x = 0
    rw [show x = _ from rfl,Module.apply_evalEquiv_symm_apply]
    exact hl he
  have ht : f x = l f := Module.apply_evalEquiv_symm_apply ℚ P f l
  exact hn (by rw [← ht,h,map_zero])

theorem all_units [Module.Finite ℚ P]
    (h : ∀ i, normalized R ((φ i).smulRight (v i)))
    (connect : ∀ i j, Relation.ReflTransGen (linked v φ) i j)
    (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (hp : ∀ y : V, (∀ i, φ i y = 0) → y = 0)
    (hR : ∀ x : P, (∀ a ∈ R, a x = 0) → x = 0)
    (f : Module.Dual ℚ P) (u : V) : f.smulRight u ∈ R := by
  have hf := full_rows hp hR f
  change (LinearMap.smulRightₗ f) u ∈ R
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,a,ha,rfl⟩ := hx
    exact any_output h connect hv i a ha u
  | zero => rw [map_zero,LinearMap.zero_apply]; exact R.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add,LinearMap.add_apply]
    exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul,LinearMap.smul_apply]
    exact R.smul_mem a hx

theorem matrix_sum [Module.Finite ℚ V]
    (u : ∀ f : Module.Dual ℚ P, ∀ w, f.smulRight w ∈ R) (a : P →ₗ[ℚ] V) :
    a ∈ R := by
  let b := Module.finBasis ℚ V
  have eq : (∑ i, ((b.coord i).comp a).smulRight (b i)) = a := by
    ext x
    rw [LinearMap.sum_apply]
    exact b.sum_repr (a x)
  rw [← eq]
  exact R.sum_mem fun i _ => u _ _

end Torelli
