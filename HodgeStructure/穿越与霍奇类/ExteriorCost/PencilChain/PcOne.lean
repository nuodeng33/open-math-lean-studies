import PcWeights

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}
variable {J : Type} {F : V →ₗ[K] J → K}
variable {n : ℕ} {keep : ℕ → J → Prop} {j : J} {e : V}

theorem weight (a : Tests P n F keep j e) (v : V) (h : Here P 0 n v) :
    v=(F v j) • e := by
  apply a.inj
  funext t
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases r : t=j
  · rw [r,a.unit,mul_one]
  obtain ⟨k,hk,rk⟩ := a.sep _ r
  rw [a.rest _ r,mul_zero]
  have z := a.reject k hk v t rk
  rwa [h k (by omega) (by omega)] at z

def One (Z : Module.End K H) (y : H) :=
    y ≠ 0 ∧ (∃ x, Z x = y) ∧ (∀ x, ∃ b : K, Z x = b • y)

theorem capture (t : Tubes P U D) (a : Exact P U D) (s : Tests P n F keep j e) :
    One (depth P U D 0 n) (U 0 e) := by
  have f := first s
  have inj := (a 0 e (f 0 le_rfl (by omega))).1
  refine ⟨fun z => unit_ne s (inj z),(image t a 0 n _).mpr ⟨_,f,rfl⟩,?_⟩
  intro x
  obtain ⟨v,k,h⟩ := (image t a 0 n _).mp ⟨x,rfl⟩
  exact ⟨F v j,by rw [← h]; exact (congrArg (U 0) (weight s v k)).trans (map_smul _ _ _)⟩

end PencilChain
