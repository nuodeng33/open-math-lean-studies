import BeamBound
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    [FiniteDimensional k A] {d : ℕ}

def block (I : Ideal A) (d : ℕ) : Submodule A (Fin d → A) where
  carrier := {x | ∀ i, x i ∈ I}
  add_mem' := fun hx hy i => I.add_mem (hx i) (hy i)
  zero_mem' := fun _ => I.zero_mem
  smul_mem' := fun a _ hx i => I.smul_mem a (hx i)

def asPi (I : Ideal A) (d : ℕ) :
    ((block I d).restrictScalars k) ≃ₗ[k] (Fin d → (I.restrictScalars k)) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun f := ⟨fun i => (f i).val,fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem box_size (I : Ideal A) (d : ℕ) : dimK k (block I d) = d * dimK k I := by
  unfold dimK
  rw [(asPi k I d).finrank_eq,finrank_pi_fintype]
  simp

theorem multiple (m : Ideal A) (I : Ideal A) (d : ℕ) :
    m • (block I d) ≤ block (m • I) d := by
  apply Submodule.smul_le.mpr
  intro a ha x hx
  exact fun i => smul_mem_smul ha (hx i)

end
end Sections
