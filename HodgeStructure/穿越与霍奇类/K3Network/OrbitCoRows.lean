import OrbitCoPass

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}


def rows (R : Fin n → V →ₗ[K] V) : Submodule K (Fin n → V) where
  carrier := {x | ∀ i, x i ∈ LinearMap.range (R i)}
  zero_mem' := by
    intro i
    exact (LinearMap.range (R i)).zero_mem
  add_mem' := by
    intro x y hx hy i
    exact (LinearMap.range (R i)).add_mem (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    exact (LinearMap.range (R i)).smul_mem c (hx i)

def Simple (R : Fin n → V →ₗ[K] V) : Prop :=
  ∀ P : Submodule K V, (∀ v ∈ P, ∀ i, v + R i v ∈ P) → P = ⊥ ∨ P = ⊤

def ActsSimply (a : K) (R : Fin n → V →ₗ[K] V) : Prop :=
  Stable a R (rows R) ∧
    ∀ U : Submodule K (Fin n → V), U ≤ rows R → Stable a R U → U = ⊥ ∨ U = rows R

variable {a b : K} {R : Fin n → V →ₗ[K] V}

theorem rowsStable (a : K) (R : Fin n → V →ₗ[K] V) : Stable a R (rows R) := by
  intro x hx i
  apply (rows R).add_mem hx
  intro j
  rw [column]
  apply (LinearMap.range (R j)).add_mem (LinearMap.mem_range_self (R j) _)
  split
  next h => subst j; exact (LinearMap.range (R i)).smul_mem _ (hx i)
  · exact (LinearMap.range (R j)).zero_mem

theorem rowsLift (one : a ≠ 1) (y : Fin n → V) (hy : allColumns a R y ∈ rows R) :
    y ∈ rows R := by
  intro i
  have hh : (∑ j, column a R j (y j)) i ∈ LinearMap.range (R i) := hy i
  rw [row] at hh
  have ht := (LinearMap.range (R i)).sub_mem hh (LinearMap.mem_range_self (R i) (cut a y i.val))
  rw [add_sub_cancel_left] at ht
  have hu := (LinearMap.range (R i)).smul_mem (a - 1)⁻¹ ht
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr one)] at hu

theorem hitRows [FiniteDimensional K V] (turn : Turn R b) (ne : a*b ≠ 1)
    (one : a ≠ 1) {U : Submodule K (Fin n → V)} (h : source a R U = ⊤) :
    rows R ≤ U := by
  intro x hx
  obtain ⟨y, rfl⟩ := columnsSpan turn ne one x
  have hy := rowsLift one y hx
  change (∑ j, column a R j (y j)) ∈ U
  apply Submodule.sum_mem
  intro i _
  obtain ⟨v, hv⟩ := hy i
  have he : v ∈ source a R U := by rw [h]; exact Submodule.mem_top
  rw [← hv]
  exact he i

theorem vanishRows (nz : a ≠ 0) {U : Submodule K (Fin n → V)} (st : Stable a R U)
    (h : source a R U = ⊥) : U = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  funext i
  have h0 := pass nz st (extract st hx i)
  rw [h] at h0
  exact h0

theorem full [FiniteDimensional K V] (turn : Turn R b) (ne : a*b ≠ 1)
    (one : a ≠ 1) (nz : a ≠ 0) (irr : Simple R) : ActsSimply a R := by
  refine ⟨rowsStable a R, ?_⟩
  intro U h st
  have stable : ∀ v ∈ source a R U, ∀ i, v + R i v ∈ source a R U := by
    intro v hv i
    exact (source a R U).add_mem hv (principal nz st v hv i)
  rcases irr _ stable with h0 | h1
  · exact Or.inl (vanishRows nz st h0)
  · exact Or.inr (le_antisymm h (hitRows turn ne one h1))

end OrbitCo