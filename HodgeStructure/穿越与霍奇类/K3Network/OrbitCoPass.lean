import OrbitCoSpan

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}


def twist (a : K) (R : Fin n → V →ₗ[K] V) (i : Fin n)
    (x : Fin n → V) : Fin n → V :=
  x + column a R i (x i)

def Stable (a : K) (R : Fin n → V →ₗ[K] V) (U : Submodule K (Fin n → V)) : Prop :=
  ∀ x ∈ U, ∀ i, twist a R i x ∈ U

def source (a : K) (R : Fin n → V →ₗ[K] V) (U : Submodule K (Fin n → V)) :
    Submodule K V where
  carrier := {v | ∀ i, column a R i (R i v) ∈ U}
  zero_mem' := by
    intro i
    rw [map_zero]
    have h : column a R i 0 = 0 := by
      funext j
      simp [column, slope]
    rw [h]
    exact U.zero_mem
  add_mem' := by
    intro x y hx hy i
    rw [map_add, columnAdd]
    exact U.add_mem (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    rw [map_smul, columnSmul]
    exact U.smul_mem c (hx i)

variable {a : K} {R : Fin n → V →ₗ[K] V} {U : Submodule K (Fin n → V)}

theorem extract (st : Stable a R U) {x : Fin n → V} (hx : x ∈ U) (i : Fin n) :
    column a R i (x i) ∈ U := by
  have h := U.sub_mem (st x hx i) hx
  rw [twist, add_sub_cancel_left] at h
  exact h

theorem unscale (nz : a ≠ 0) {v : V} {i : Fin n}
    (h : column a R i (a • v) ∈ U) : column a R i v ∈ U := by
  rw [columnSmul] at h
  have e := U.smul_mem a⁻¹ h
  rw [inv_smul_smul₀ nz] at e
  exact e

theorem pass (nz : a ≠ 0) (st : Stable a R U) {i : Fin n} {v : V}
    (hv : column a R i v ∈ U) : v ∈ source a R U := by
  intro j
  have h := extract st hv j
  by_cases hj : j = i
  · subst j
    have e : column a R i v i = a • R i v + (a - 1) • v := by
      simp [column, slope]
    rw [e, columnAdd, columnSmul a R i (a-1)] at h
    apply unscale nz
    have hs := U.sub_mem h (U.smul_mem (a - 1) hv)
    rwa [add_sub_cancel_right] at hs
  · have e : column a R i v j = R j (slope a j.val i v) := by
      simp [column, hj]
    rw [e, slope] at h
    split at h
    · exact h
    · rw [map_smul] at h
      exact unscale nz h

theorem principal (nz : a ≠ 0) (st : Stable a R U) :
    ∀ v ∈ source a R U, ∀ i, R i v ∈ source a R U := by
  intro v hv i
  exact pass nz st (hv i)

end OrbitCo