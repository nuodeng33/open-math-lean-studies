import RigidityFamily
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
open Module Polynomial Filter
namespace ImageRigidity
namespace ClassData

variable {K V I : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V] {r : ℕ} {L : Filter I} [L.NeBot]
  {E : I → Submodule K V} {R : Type*} [CommRing R] {C₀ : R[X]}

theorem scalar (d : ClassData E L C₀ r) {T : End K V}
    (h : ∀ᶠ x in L, ∀ v ∈ E x, T v ∈ E x) : ∃ a : K, T = a • LinearMap.id := by
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hne := (End.hasEigenvector_iff.mp hv).2
  let F : End K V := T - a • LinearMap.id
  have hf : F v = 0 := by simp [F, hv.apply_eq_smul]
  have hs : ∀ᶠ x in L, ∀ w ∈ E x, F w ∈ E x := by
    refine h.mono fun x hx w hw => ?_
    exact (E x).sub_mem (hx w hw) ((E x).smul_mem a hw)
  refine ⟨a, sub_eq_zero.mp ?_⟩
  rcases d.dichotomy d hs with hz|hi
  · exact hz
  · exact (hne (hi.1 (hf.trans (map_zero F).symm))).elim

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {E' : I → Submodule K V'} {S : Type*} [CommRing S] {C' : S[X]}

theorem proportional (d : ClassData E L C₀ r) (d' : ClassData E' L C' r)
    {T U : V →ₗ[K] V'} (hu : U ≠ 0) (h : ∀ᶠ x in L, ∀ v ∈ E x, T v ∈ E' x)
    (h' : ∀ᶠ x in L, ∀ v ∈ E x, U v ∈ E' x) : ∃ a : K, T = a • U := by
  have hb := (d.dichotomy d' h').resolve_left hu
  let e := LinearEquiv.ofBijective U hb
  have hk : finrank K U.ker ≤ r :=
    (Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hb.1)).le.trans (Nat.zero_le r)
  have hmap := d.image_eq d' h' hk
  let F : End K V := e.symm.toLinearMap.comp T
  have hf : ∀ᶠ x in L, ∀ v ∈ E x, F v ∈ E x := by
    refine (h.and hmap).mono ?_
    rintro x ⟨hx,hx'⟩ v hv
    have ht := hx v hv
    rw [← hx'] at ht
    obtain ⟨w,hw,he⟩ := ht
    change e.symm (T v) ∈ E x
    rw [← he]
    change e.symm (e w) ∈ E x
    rwa [e.symm_apply_apply]
  obtain ⟨a, ha⟩ := d.scalar hf
  refine ⟨a, ?_⟩
  ext v
  have he : e.symm (T v) = a • v := DFunLike.congr_fun ha v
  have ht := congrArg e he
  rw [e.apply_symm_apply, map_smul] at ht
  exact ht

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Full rank is only required at generic points. Joint kernel is tested on all points. -/
theorem slope (d : ClassData E L C₀ r) {A : I → W →ₗ[K] V}
    (ha : ∀ᶠ x in L, (A x).range = E x) (hk : ∀ w, (∀ x, A x w = 0) → w = 0)
    {T : End K V} {B : End K W} (h : ∀ x w, T (A x w) = A x (B w)) :
    ∃ a : K, T = a • LinearMap.id ∧ B = a • LinearMap.id := by
  have hs : ∀ᶠ x in L, ∀ v ∈ E x, T v ∈ E x := by
    refine ha.mono fun x hx v hv => ?_
    rw [← hx] at hv ⊢
    obtain ⟨w,rfl⟩ := hv
    exact ⟨B w, (h x w).symm⟩
  obtain ⟨a, ht⟩ := d.scalar hs
  refine ⟨a, ht, ?_⟩
  ext w
  apply sub_eq_zero.mp
  refine hk _ fun x => ?_
  rw [map_sub, ← h, ht]
  simp

end ClassData
end ImageRigidity
