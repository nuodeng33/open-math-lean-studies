import OrbitCoRays
import OrbitCoMark

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}


variable {a b : K} {v : Fin n → V} {q : Fin n → V →ₗ[K] K}
  [FiniteDimensional K V]

theorem reflecting (nz : a ≠ 0) (one : a ≠ 1) (ne : a*b ≠ 1)
    (vne : ∀ i, v i ≠ 0) (onto : ∀ i, ∃ y, q i y = 1)
    (turn : Turn (trans v q) b) (irr : Simple (trans v q))
    (U : Submodule K (Fin n → K))
    (st : ∀ x ∈ U, ∀ i, ray (letter K i) (mark a v q i) a x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  have sub : U.map (embed K v) ≤ rows (trans v q) := by
    rw [← image onto]
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self _ _
  have stable : Stable a (trans v q) (U.map (embed K v)) := by
    rintro _ ⟨x,hx,rfl⟩ i
    exact ⟨_, st x hx i, (commute one v q x i).symm⟩
  rcases (full turn ne one nz irr).2 _ sub stable with h | h
  · left
    apply bot_unique
    intro x hx
    have hv : embed K v x ∈ U.map (embed K v) := ⟨x, hx,rfl⟩
    rw [h] at hv
    change x = 0
    apply inject vne
    rw [map_zero]
    exact hv
  · right
    apply top_unique
    intro x _
    have hx : embed K v x ∈ U.map (embed K v) := by
      rw [h, ← image onto]
      exact LinearMap.mem_range_self _ _
    obtain ⟨y, hy, hxy⟩ := hx
    rwa [← inject vne hxy]

theorem specialLinear [CharZero K] (seed : Fin n) (nz : a ≠ 0) (neq : a ≠ a⁻¹)
    (vne : ∀ i, v i ≠ 0) (onto : ∀ i, ∃ y, q i y = 1)
    (sq : ∀ i, q i (v i) = 0)
    (turn : Turn (trans v q) 1) (irr : Simple (trans v q))
    (L : Submodule K (Operators K (Fin n → K))) (ns : ¬ Scalars L)
    (br : brackets L)
    (norm : ∀ i, normalized a (letter K i) (mark a v q i) L) :
    LinearMap.ker (LinearMap.trace K (Fin n → K)) ≤ L := by
  have one : a ≠ 1 := fun h => neq (by rw [h, inv_one])
  have gen : Generated a L := by
    intro U st
    exact reflecting nz one (by rw [mul_one]; exact one) vne onto turn irr U
      (fun x hx i => st _ _ (onMark one sq i) (norm i) x hx)
  exact raySpecial neq gen ns br (onMark one sq seed) (norm seed)

end OrbitCo