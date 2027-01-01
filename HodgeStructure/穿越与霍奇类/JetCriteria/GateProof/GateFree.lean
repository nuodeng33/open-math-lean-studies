import GateSolve
namespace Gate
open Module
variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K L]
variable {A : ℕ → Submodule K L} {B : ℕ → Submodule K V}
  {c : ℕ → ℕ} {R : L →ₗ[K] V}


omit [FiniteDimensional K L] in
theorem extendThrough (ι : L →ₗ[K] V) (P : Submodule K V) (f : L →ₗ[K] K)
    (h : ∀ x, ι x ∈ P → f x = 0) :
    ∃ g : V →ₗ[K] K, (∀ x, g (ι x) = f x) ∧ ∀ z ∈ P, g z = 0 := by
  classical
  by_cases hn : ∃ x, f x ≠ 0
  · obtain ⟨x,hx⟩ := hn
    let t := (f x)⁻¹ • x
    have ht : f t = 1 := by
      unfold t
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]
    let Y := f.ker.map ι ⊔ P
    have hy : ι t ∉ Y := by
      intro hb
      obtain ⟨_,hm,z,hz,eq⟩ := Submodule.mem_sup.mp hb
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hm
      have hc : ι (t-v) ∈ P := by rw [map_sub,←eq,add_sub_cancel_left];exact hz
      have := h _ hc
      rw [map_sub,ht,(LinearMap.mem_ker.mp hv),sub_zero] at this
      exact one_ne_zero this
    obtain ⟨g,hg,hone⟩ := LinearMap.exists_extend_of_notMem (0 : Y →ₗ[K] K) hy 1
    have hz : ∀ z ∈ Y, g z = 0 := fun z h => DFunLike.congr_fun hg (⟨z,h⟩ : Y)
    refine ⟨g,?_,fun z h => hz z ((le_sup_right : P ≤ Y) h)⟩
    intro y
    have km : y - f y • t ∈ f.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,ht,smul_eq_mul,mul_one,sub_self]
    have hm : ι (y - f y • t) ∈ Y :=
      (le_sup_left : f.ker.map ι ≤ Y) (Submodule.mem_map.mpr ⟨_,km,rfl⟩)
    have := hz _ hm
    rw [map_sub,map_smul,map_sub,map_smul,hone,smul_eq_mul,mul_one] at this
    exact sub_eq_zero.mp this
  exact ⟨0,fun x => Eq.symm (of_not_not fun hx => hn ⟨x,hx⟩),fun _ _ => rfl⟩

theorem uncapped (h : ∀ i, ∀ x ∈ A i, R x ∈ B i) :
    Test A B (fun s => s * finrank K L) R := by
  intro l r hlr
  rcases hlr.eq_or_lt with he | hlt
  · rw [he,(lossZero _ _ _).mpr (h r),zero_add]
  have hi : loss R (A r) (B l) ≤ finrank K L :=
    (levelCut R (A r) (B l)).finrank_range_le.trans (A r).finrank_le
  have lo := Nat.mul_le_mul_right (finrank K L) hlt
  rw [Nat.succ_mul] at lo
  dsimp only
  omega

end Gate
