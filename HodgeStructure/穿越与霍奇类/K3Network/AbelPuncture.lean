import AbelGrid

/-! From the geometric rank bound and the commutator relation to trivial
puncture monodromy, for every characteristic-zero field. -/

noncomputable section

namespace KSAbel

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem split_column (M : Module.End K V) (h : Module.finrank K (range M) ≤ 1) :
    ∃ (v : V) (φ : V →ₗ[K] K), M = φ.smulRight v := by
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp h
  have hm : ∀ x : V, ∃ t : K, t • (w : V) = M x := by
    intro x
    obtain ⟨t,ht⟩ := hw (M.rangeRestrict x)
    exact ⟨t, congrArg Subtype.val ht⟩
  choose c hc using hm
  by_cases hz : (w : V) = 0
  · refine ⟨0, 0, ?_⟩
    ext x
    rw [← hc x, hz]
    simp
  let φ : V →ₗ[K] K :=
    { toFun := c
      map_add' := fun x y => (smul_left_injective K hz) (by
        simp only [add_smul, hc, map_add])
      map_smul' := fun s x => (smul_left_injective K hz) (by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, hc, map_smul]) }
  exact ⟨w, φ, LinearMap.ext fun x => (hc x).symm⟩

theorem puncture [CharZero K] (A B C : Module.End K V)
    (hrel : A * B = C * (B * A))
    (hr : Module.finrank K (range (C - 1)) ≤ 1)
    (hb : Function.Surjective (B * A))
    (irr : ∀ U : Submodule K V, U ≤ U.comap A → U ≤ U.comap B → U = ⊥ ∨ U = ⊤) :
    C = 1 := by
  obtain ⟨v,φ,h⟩ := split_column (C - 1) hr
  have factor : A * B - B * A = (φ.comp (B * A)).smulRight v := by
    rw [hrel, ← show (C - 1) * (B * A) = C * (B * A) - B * A by rw [sub_mul, one_mul], h]
    rfl
  have comm := commute_of_irreducible A B v _ factor irr
  ext x
  obtain ⟨y,rfl⟩ := hb x
  exact DFunLike.congr_fun (hrel.symm.trans comm) y

end KSAbel