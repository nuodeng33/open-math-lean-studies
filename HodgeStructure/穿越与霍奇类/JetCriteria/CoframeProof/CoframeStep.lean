import CoframeFlip

noncomputable section
namespace Coframe

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {b : ℕ}

structure Mixed (R : Type*) [CommRing R] [Module R V] (x z : Fin b → V) where
  inv : Fin b → V →ₗ[R] (Fin (b+1) → R)
  left : ∀ j i, i ≤ j → inv j (z i) = Pi.single i.castSucc 1
  right : ∀ j i, j ≤ i → inv j (x i) = Pi.single i.succ 1

def diff (j : Fin b) (T : V →ₗ[R] (Fin (b+1) → R)) : V →ₗ[R] R where
  toFun v := T v j.succ - T v j.castSucc
  map_add' a d := by rw [map_add, Pi.add_apply, Pi.add_apply]; abel
  map_smul' a d := by simp [mul_sub]

variable {x z : Fin b → V}

theorem columns (m : Mixed R x z) (j : Fin b) :
    diff j (m.inv j) (x j) = 1 ∧ diff j (m.inv j) (z j) = -1 ∧
    (∀ i < j, diff j (m.inv j) (z i) = 0) ∧
    (∀ i > j, diff j (m.inv j) (x i) = 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [diff, LinearMap.coe_mk, AddHom.coe_mk,
       m.right j j (le_refl _), Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp
  · simp only [diff, LinearMap.coe_mk, AddHom.coe_mk,
       m.left j j (le_refl _), Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp
  · intro i hi
    simp only [diff, LinearMap.coe_mk, AddHom.coe_mk,
       m.left j i hi.le, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp
  · intro i hi
    simp only [diff, LinearMap.coe_mk, AddHom.coe_mk,
       m.right j i hi.le, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp

def move (m : Mixed R x z) (j : Fin b) : V ≃ₗ[R] V :=
  reflect (x j) (z j) (diff j (m.inv j)) (columns m j).1 (columns m j).2.1

theorem oneStep (m : Mixed R x z) (j i : Fin b) :
    move m j (if i < j then z i else x i) =
      if i ≤ j then z i else x i := by
  obtain ⟨_, _, h, k⟩ := columns m j
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [ite_eq_left hij, ite_eq_left hij.le]
    exact stay _ _ _ _ _ _ (h i hij)
  · subst i
    rw [ite_eq_right (lt_irrefl _), ite_eq_left (le_refl _)]
    exact hit _ _ _ _ _
  · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_right (not_le.mpr hij)]
    exact stay _ _ _ _ _ _ (k i hij)

end Coframe
