import PoolSmall

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Q : Matrix ι ι ℤ}
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def localAtoms (Q : Matrix ι ι ℤ) : Set (Matrix ι ι ℝ) :=
  {X | ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ x, toR Q *ᵥ x = 0 → castVec z ⬝ᵥ x = 0) ∧
    toR (outer z) = X}

def project (C : Matrix κ ι ℤ) : Matrix κ κ ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun Y := (toR C)ᵀ * Y * toR C
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

omit [DecidableEq ι] in
theorem project_atoms {C : Matrix κ ι ℤ} {D : Matrix ι κ ℤ}
    (h : Split Q C D) (hp : (toR Q).PosSemidef) :
    project C '' atoms κ ⊆ localAtoms Q := by
  rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
  refine ⟨Cᵀ *ᵥ m,transported h hm,fun _ hx => respects h hp m hx,?_⟩
  change _ = (toR C)ᵀ * toR (outer m) * toR C
  rw [converted,converted,move_vec,toR_transpose,mul_vecMulVec,vecMulVec_mul,mulVec_transpose]

theorem same_support (hp : (toR Q).PosSemidef) (hn : Q ≠ 0) :
    toR Q ∈ convexHull ℝ (localAtoms Q) := by
  obtain ⟨n,hp0,C,D,h⟩ := split_coordinates hn
  let _ : Nonempty (Fin n) := ⟨⟨0,hp0⟩⟩
  obtain ⟨_,hs,hd,he⟩ := lift_section h hp
  apply convexHull_mono (project_atoms h hp)
  rw [←LinearMap.image_convexHull]
  exact ⟨_,integral_hull hs hd,he⟩

end
end TestCost
