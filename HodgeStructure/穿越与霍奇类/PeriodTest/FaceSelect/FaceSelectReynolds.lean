import FaceSelectTransfer
import FaceSelectDegree

/-! Separation after projecting onto invariants. The orbit-closure construction
and the existence and splitting of the projection are inputs. -/

namespace FaceSelect

variable {D R K I : Type*} [AddCommMonoid D]
  [Field K] [CommRing R] [Algebra K R]

def evalAt (x : R →ₐ[K] K) : R →* K := x.toRingHom.toMonoidHom

def summands (G : Grading D R) (o : R →ₐ[K] K) (L : I → D →+ ℤ)
    (s : Finset I) (δ : ℕ) : Set R :=
  {p | (∃ c : K, p = algebraMap K R c) ∨
    (o p = 0 ∧ ∃ d, p ∈ G.part d ∧ 0 < G.cost d ∧ G.cost d ≤ δ ∧
      ∀ i ∈ s, L i d = 0)}

theorem homogeneous {G : Grading D R} {x o : R →ₐ[K] K}
    {L : I → D →+ ℤ} {s : Finset I} {δ : ℕ} {g : R}
    (hg : g ∈ Submodule.span K (summands G o L s δ)) (hne : x g ≠ o g) :
    ∃ d, EqSeen G (evalAt x) L s d ∧ G.cost d ≤ δ := by
  by_contra hn
  have h : Submodule.span K (summands G o L s δ) ≤
      LinearMap.ker (x.toLinearMap - o.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro p hp
    apply LinearMap.mem_ker.mpr
    change x p - o p = 0
    rw [sub_eq_zero]
    rcases hp with ⟨c, rfl⟩ | ⟨ho, d, hp, hd, hle, hz⟩
    · rw [x.commutes, o.commutes]
    · rw [ho]
      by_contra he
      exact hn ⟨d, ⟨⟨hd, p, hp, he⟩, hz⟩, hle⟩
  exact hne (sub_eq_zero.mp (LinearMap.mem_ker.mp (h hg)))

theorem average {x o : R →ₐ[K] K} {W : Submodule K R}
    {f : R} (hf : f ∈ W) (ho : o f ≠ 0)
    (hx : W ≤ LinearMap.ker x.toLinearMap)
    {P : R →ₗ[K] R}
    (h1 : P 1 = 1) (hw : ∀ p ∈ W, P p ∈ W)
    (hz : ∀ p, o p = 0 → o (P p) = 0) : x (P f) ≠ o (P f) := by
  have he : o (P (f - (o f) • (1 : R))) = 0 :=
    hz _ (by rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self])
  rw [map_sub, map_smul, h1, map_sub, map_smul, map_one, smul_eq_mul,
    mul_one, sub_eq_zero] at he
  have hxz : x (P f) = 0 := LinearMap.mem_ker.mp (hx (hw f hf))
  rw [hxz, he]
  exact ho.symm

end FaceSelect
