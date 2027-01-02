import OrbitCoCut

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}


def Turn (R : Fin n → V →ₗ[K] V) (b : K) : Prop :=
  ∀ u : ℕ → V, (∀ i : Fin n, u (i.val + 1) = u i.val + R i (u i.val)) →
    u n = b • u 0

theorem columnAdd (a : K) (R : Fin n → V →ₗ[K] V) (i : Fin n) (v w : V) :
    column a R i (v+w) = column a R i v + column a R i w := by
  funext j
  simp only [Pi.add_apply, column, slope]
  split_ifs <;> simp <;> abel

theorem columnSmul (a : K) (R : Fin n → V →ₗ[K] V) (i : Fin n) (c : K) (v : V) :
    column a R i (c • v) = c • column a R i v := by
  funext j
  simp only [Pi.smul_apply, column, slope]
  split_ifs <;> simp [smul_add, smul_comm a c, smul_comm (a-1) c]

def allColumns (a : K) (R : Fin n → V →ₗ[K] V) :
    (Fin n → V) →ₗ[K] (Fin n → V) where
  toFun y := ∑ i, column a R i (y i)
  map_add' y z := by simp [columnAdd, Finset.sum_add_distrib]
  map_smul' c y := by simp [columnSmul, Finset.smul_sum]

theorem separate {a b : K} {R : Fin n → V →ₗ[K] V}
    (turn : Turn R b) (ne : a*b ≠ 1) (one : a ≠ 1)
    (y : Fin n → V) (zero : allColumns a R y = 0) : y = 0 := by
  have step : ∀ i : Fin n, cut a y (i.val+1) =
      cut a y i.val + R i (cut a y i.val) := by
    intro i
    have h : (∑ j, column a R j (y j)) i = 0 := congrFun zero i
    rw [row] at h
    rw [cutStep, eq_neg_of_add_eq_zero_left h, sub_eq_add_neg]
  have origin : cut a y 0 = 0 := by
    have e := cutEnds a y
    rw [turn _ step, smul_smul] at e
    have hf : (a*b - 1) • cut a y 0 = 0 := by
      rw [sub_smul, one_smul, ← e, sub_self]
    exact (smul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr ne)
  have every : ∀ j, j ≤ n → cut a y j = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => origin
    | succ j ih =>
      intro hj
      have he : cut a y (j+1) = cut a y j + R ⟨j, hj⟩ (cut a y j) :=
        step ⟨j, hj⟩
      rw [he, ih (Nat.le_of_succ_le hj), map_zero, add_zero]
  funext i
  have h : (∑ j, column a R j (y j)) i = 0 := congrFun zero i
  rw [row, every _ i.isLt.le, map_zero, zero_add] at h
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr one)

theorem columnsSpan [FiniteDimensional K V] {a b : K}
    {R : Fin n → V →ₗ[K] V} (turn : Turn R b) (ne : a*b ≠ 1) (one : a ≠ 1) :
    Function.Surjective (allColumns a R) := by
  apply LinearMap.surjective_of_injective
  intro x y h
  exact sub_eq_zero.mp (separate turn ne one (x-y) (by rw [map_sub, h, sub_self]))

end OrbitCo