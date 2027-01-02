import OrbitCoRows
import OrbitCoAd

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}


def trans (v : Fin n → V) (q : Fin n → V →ₗ[K] K) (i : Fin n) : V →ₗ[K] V :=
  (q i).smulRight (v i)

def mark (a : K) (v : Fin n → V) (q : Fin n → V →ₗ[K] K) (i j : Fin n) : K :=
  (a-1)⁻¹ * (q j (slope a j.val i (v i)) + if j = i then a-1 else 0)

def letter (K : Type) [Field K] (i : Fin n) : (Fin n → K) →ₗ[K] K :=
  LinearMap.proj i

def embed (K : Type) [Field K] [Module K V] (v : Fin n → V) :
    (Fin n → K) →ₗ[K] (Fin n → V) where
  toFun x i := x i • v i
  map_add' x y := by ext i; simp [add_smul]
  map_smul' c x := by ext i; simp [smul_smul]

variable {a : K} {v : Fin n → V} {q : Fin n → V →ₗ[K] K}

theorem inject (nz : ∀ i, v i ≠ 0) : Function.Injective (embed K v) := by
  intro x y h
  funext i
  have eq : x i • v i = y i • v i := congrFun h i
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (x i - y i) • v i = 0 by
    rw [sub_smul, eq, sub_self])).resolve_right (nz i))

theorem image (onto : ∀ i, ∃ y, q i y = 1) :
    LinearMap.range (embed K v) = rows (trans v q) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩ i
    obtain ⟨w, hw⟩ := onto i
    refine ⟨x i • w, ?_⟩
    change q i (x i • w) • v i = x i • v i
    rw [map_smul, hw, smul_eq_mul, mul_one]
  · intro y hy
    have h : ∀ i, ∃ z, q i z • v i = y i := fun i => hy i
    choose z hz using h
    exact ⟨fun i => q i (z i), funext hz⟩

theorem onMark (one : a ≠ 1) (sq : ∀ i, q i (v i) = 0) (i : Fin n) :
    letter K i (mark a v q i) = 1 := by
  change mark a v q i i = 1
  simp [mark, slope, sq i, sub_ne_zero.mpr one]

theorem columnMark (one : a ≠ 1) (v : Fin n → V) (q : Fin n → V →ₗ[K] K)
    (i : Fin n) :
    column a (trans v q) i (v i) = (a-1) • embed K v (mark a v q i) := by
  funext j
  change q j (slope a j.val i (v i)) • v j +
      (if j = i then (a-1) • v i else 0) =
        (a-1) • (mark a v q i j • v j)
  rw [mark, smul_smul, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr one), one_mul]
  by_cases h : j = i <;> simp [h, add_smul]

theorem commute (one : a ≠ 1) (v : Fin n → V) (q : Fin n → V →ₗ[K] K)
    (x : Fin n → K) (i : Fin n) :
    twist a (trans v q) i (embed K v x) =
      embed K v (ray (letter K i) (mark a v q i) a x) := by
  change embed K v x + column a (trans v q) i (x i • v i) =
    embed K v (x + (a-1) • (x i • mark a v q i))
  rw [columnSmul, columnMark one, map_add, map_smul, map_smul, smul_comm]

end OrbitCo