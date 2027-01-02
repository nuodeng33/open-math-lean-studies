import CoframePass

noncomputable section
namespace Coframe

variable {R E F W : Type*} [CommRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup W] [Module R W]

def corner (S : (E × W) ≃ₗ[R] (F × W)) : E →ₗ[R] F where
  toFun x := (S (x,0)).1
  map_add' x y := by
    have e : (x+y,(0:W)) = (x,0)+(y,0) := by simp
    rw [e,map_add]; rfl
  map_smul' a x := by
    have e : (a • x,(0:W)) = a • (x,0) := by simp
    rw [e,map_smul]; rfl

theorem undo (S : (E × W) ≃ₗ[R] (F × W)) (h : ∀ y, S (0,y) = (0,y)) (x : E) :
    corner S.symm (corner S x) = x := by
  let z := S (x,0)
  have e : (z.1,0) = z - (0,z.2) := by ext <;> simp
  have a : S.symm (0,z.2) = (0,z.2) := by
    rw [← h z.2, LinearEquiv.symm_apply_apply]
  change (S.symm (z.1,0)).1 = x
  rw [e,map_sub,a]
  simp [z]

theorem compress (S : (E × W) ≃ₗ[R] (F × W)) (h : ∀ y, S (0,y) = (0,y)) :
    ∃ T : E ≃ₗ[R] F, (∀ x, T x = (S (x,0)).1) ∧ (∀ y, T.symm y = (S.symm (y,0)).1) := by
  have g : ∀ y, S.symm (0,y) = (0,y) := by
    intro y
    rw [← h, LinearEquiv.symm_apply_apply]
  let T : E ≃ₗ[R] F := { corner S with
    invFun := corner S.symm
    left_inv := undo S h
    right_inv := undo S.symm g }
  exact ⟨T,fun _ => rfl,fun _ => rfl⟩

variable {b : ℕ}

theorem rows (S : (E × (Fin b → R)) ≃ₗ[R] (F × (Fin b → R)))
    (f : ∀ i, S (0,Pi.single i 1) = (0,Pi.single i 1)) :
    ∀ y : Fin b → R, S (0,y) = (0,y) := by
  intro y
  have h : (∑ i, y i • Pi.single i (1:R)) = y := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change S (LinearMap.inr R E _ y) = LinearMap.inr R F _ y
  rw [← h, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, map_smul, map_smul]
  exact congrArg (fun z => y i • z) (f i)

end Coframe
