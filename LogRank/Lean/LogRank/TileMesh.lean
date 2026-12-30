module

public import LogRank.TileCount
public import LogRank.TileWidth

/-! Integral functions on a single retained block in the natural scale of its evaluation lattice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [Fintype X] {V : Submodule ℝ (EuclideanSpace ℝ X)} {l : ℝ}

/-- The integer points in the real column space, after division by l. -/
def mesh (V : Submodule ℝ (EuclideanSpace ℝ X)) (l : ℝ) :
    Submodule ℤ (EuclideanSpace ℝ X) where
  carrier := {x | x ∈ V ∧ integral (l • x)}
  zero_mem' := ⟨V.zero_mem,fun _ => ⟨0,by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    refine ⟨V.add_mem hx hy,fun i => ?_⟩
    obtain ⟨z,hz⟩ := h i
    obtain ⟨w,hw⟩ := h' i
    refine ⟨z+w,?_⟩
    rw [smul_add,PiLp.add_apply,hz,hw,Int.cast_add]
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    rw [← Int.cast_smul_eq_zsmul ℝ]
    refine ⟨V.smul_mem _ hx,fun i => ?_⟩
    obtain ⟨z,hz⟩ := h i
    refine ⟨a*z,?_⟩
    rw [smul_comm,PiLp.smul_apply,hz,smul_eq_mul,Int.cast_mul]

omit [Fintype X] in
theorem mesh_mem (hl : 0 < l) {v : EuclideanSpace ℝ X} (hv : v ∈ V) (hi : integral v) :
    l⁻¹ • v ∈ mesh V l :=
  ⟨V.smul_mem _ hv,by rwa [smul_inv_smul₀ hl.ne']⟩

theorem mesh_dim (V : Submodule ℝ (EuclideanSpace ℝ X)) (l : ℝ) :
    dim (mesh V l) ≤ Module.finrank ℝ V :=
  Submodule.finrank_mono (Submodule.span_le.mpr (fun _ h => h.1))

theorem mesh_weak (hl : 0 < l) (hw : width V l) : Weak (mesh V l) := by
  intro k b hb hi
  let f : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X := l • LinearMap.id
  have hf : Function.Injective f := smul_right_injective _ hl.ne'
  have he := hw (fun i => l • b i) (hi.map' f (LinearMap.ker_eq_bot.mpr hf))
    (fun i => V.smul_mem _ (hb i).1) (fun i => (hb i).2)
  rw [mass_scale, abs_of_pos hl] at he
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (by positivity : 0 < l^k)

theorem mesh_grid {y : Y → EuclideanSpace ℝ X} (hl : 0 < l)
    (hv : ∀ i, y i ∈ V) (hi : ∀ i, integral (y i)) (S : Finset Y) :
    grid (fun i => l⁻¹ • y i) S ≤ mesh V l :=
  grid_le (fun i _ j _ => (mesh V l).sub_mem (mesh_mem hl (hv i) (hi i))
    (mesh_mem hl (hv j) (hi j)))

end LogRank.Tile
