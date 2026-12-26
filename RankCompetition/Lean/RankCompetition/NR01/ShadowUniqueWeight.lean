module

public import RankCompetition.NR01.ShadowRiesz

/-!
# Uniqueness of a positive representative forces independence
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

variable {x y : I → ℝ}


variable {u : I → ℝ} {V : Submodule ℝ (I → ℝ)} [DecidableEq I]

def UniqueWeight (V : Submodule ℝ (I → ℝ)) (u : I → ℝ) : Prop :=
  ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → (∀ x ∈ V, weight z x = weight u x) → z = u

omit [DecidableEq I] in
theorem weight_plus (u v x : I → ℝ) (t : ℝ) :
    weight (u + t • v) x = weight u x + t * weight v x := by
  simp only [weight_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,mul_sum]

theorem weight_single (i : I) (x : I → ℝ) : weight (Pi.single i 1) x = x i := by
  rw [weight_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Any active coordinate at the exposed corner occurs with strictly positive
coefficient when the exposing weight has a unique positive representative. -/
theorem UniqueWeight.strict (hun : UniqueWeight V u) (hb : b ∈ V) (hp : ∀ i, 0 < b i)
    {k : I} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ x ∈ V, (∀ i, 0 ≤ x i) → δ * x k ≤ weight u x) : 0 < u k := by
  let f : (I → ℝ) →ₗ[ℝ] ℝ := weight u - δ • LinearMap.proj k
  have hf : ∀ x ∈ V, (∀ i, 0 ≤ x i) → 0 ≤ f x := fun x hx he => sub_nonneg.mpr (h x hx he)
  obtain ⟨z,hz,he⟩ := positive_weights hb hp f hf
  have heq : z + δ • Pi.single k 1 = u := by
    apply hun
    · intro i
      have hnn : 0 ≤ (Pi.single k 1 : I → ℝ) i := by
        by_cases e : i=k <;> simp [e]
      exact add_nonneg (hz i) (mul_nonneg hd.le hnn)
    · intro x hx
      rw [weight_plus,weight_single,he x hx]
      exact sub_add_cancel (weight u x) (δ*x k)
  rw [← heq,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  exact add_pos_of_nonneg_of_pos (hz _) hd

theorem UniqueWeight.surj (hun : UniqueWeight V u) (hn : ∀ i, 0 ≤ u i)
    (hx : x ∈ V) (m : (I → ℝ) →ₗ[ℝ] ℝ) (hm : m x = 1)
    (he : ∀ i ∈ active x, 0 < u i) :
    Function.Surjective (restr (V ⊓ m.ker) (active x)) := by
  let A := active x
  let W := V ⊓ m.ker
  intro w
  by_contra h
  have hnot : w ∉ (restr W A).range := fun hw => h hw
  obtain ⟨f,hf,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let g := f.comp (evalOn I A)
  let v := coeffs g
  have hv : ∀ i, u i = 0 → 0 ≤ v i := by
    intro i hi
    have hia : i ∉ A := fun h' => (he i h').ne' hi
    have heval : evalOn I A (Pi.single i 1) = 0 := by
      funext j
      change (Pi.single i 1 : I → ℝ) j.val = 0
      exact Pi.single_eq_of_ne (show j.val ≠ i from fun h => hia (h ▸ j.property)) _
    change 0 ≤ f (evalOn I A (Pi.single i 1))
    rw [heval,map_zero]
  have hz (y : I → ℝ) (hy : y ∈ V) : weight v y = 0 := by
    let z := y - m y • x
    have hw : z ∈ W := ⟨V.sub_mem hy (V.smul_mem _ hx),LinearMap.mem_ker.mpr (by simp [z,hm])⟩
    have hey : evalOn I A y ∈ (restr W A).range := by
      refine ⟨⟨z,hw⟩,?_⟩
      funext i
      change y i - m y * x i = y i
      rw [mem_active.mp i.property,mul_zero,sub_zero]
    have hf0 : f (evalOn I A y) ∈ (restr W A).range.map f :=
      Submodule.mem_map.mpr ⟨_,hey,rfl⟩
    rw [coeffs_eval]
    simpa [hzero,g] using hf0
  obtain ⟨t,ht,hstep⟩ := positive_step hn hv
  have eq : u + t • v = u := hun _ hstep fun y hy => by rw [weight_plus,hz y hy,mul_zero,add_zero]
  have hv0 : v = 0 :=
    (smul_eq_zero.mp (add_left_cancel (eq.trans (add_zero u).symm))).resolve_left ht.ne'
  obtain ⟨y,hy⟩ := evalOn_surjective A w
  apply hf
  rw [← hy]
  change g y = 0
  rw [← coeffs_eval]
  change weight v y = 0
  simp [hv0,weight_apply]

end RankCompetition.NR01.Odd.Slice
