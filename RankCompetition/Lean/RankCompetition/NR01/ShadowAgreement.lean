module

public import RankCompetition.NR01.ShadowCapacity

/-!
# Compatibility of independently selected vertex representatives
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}

def Agree (p : Pair n r) (V T : Submodule ℝ (Fin r → ℝ)) : Prop :=
  ∀ x ∈ V, ∀ z ∈ T, p.flip.image z = 0 → weight z x = 0

omit [NeZero n] in
theorem agree_small (p : Pair n r) : Agree p p.space p.flip.enlarged := by
  intro x hx z _ hz
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [← opposite_weight,hz,Pi.zero_apply]
  | zero => exact map_zero _
  | add x y _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | smul t x _ h => rw [map_smul,h,smul_zero]

omit [NeZero n] in
theorem agree_big (p : Pair n r) : Agree p p.enlarged p.flip.space := by
  intro x hx z hz he
  have him : p.image x ∈ p.space.map p.image := by
    rw [p.image_space]
    exact hx
  obtain ⟨y,hy,hy'⟩ := Submodule.mem_map.mp him
  have hk : p.image (x-y) = 0 := by rw [map_sub,hy',sub_self]
  have h1 := agree_small p y hy z (p.flip.subset_enlarged hz) he
  have h2 := agree_small p.flip z hz (x-y) (p.ker_enlarged (LinearMap.mem_ker.mpr hk)) hk
  have h3 : weight z (x-y) = 0 := by
    rw [← h2,weight_apply,weight_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rwa [map_sub,h1,sub_zero] at h3

omit [NeZero n] in
theorem Agree.image (h : Agree p V T) (hs : Side p.flip T)
    {x z : Fin r → ℝ} (hx : x ∈ V) (hz : z ∈ T)
    (he : p.flip.image z = column i) : weight z x = p.image x i := by
  have hk : p.flip.image (z-p.U i) = 0 := by
    rw [map_sub,he,show p.flip.image (p.U i) = column i from p.flip.image_H i,sub_self]
  have h0 := h x hx _ (T.sub_mem hz (hs.lo (p.flip.H_mem i))) hk
  rw [weight_apply] at h0
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero] at h0
  rw [weight_apply,p.image_apply]
  exact h0

omit [NeZero n] in
theorem turn_rev (e : Fin n ↪ Points W b) :
    ∃ f : Fin n ↪ Points W b, (∀ i, f i = e i.rev) ∧
      (irregular f).card = (irregular e).card := by
  have hi : Function.Injective (@Fin.rev n) := fun i j h =>
    (Fin.rev_rev i).symm.trans ((congrArg Fin.rev h).trans (Fin.rev_rev j))
  let f : Fin n ↪ Points W b := ⟨fun i => e i.rev,e.injective.comp hi⟩
  refine ⟨f,fun _ => rfl,?_⟩
  have he : irregular f = (irregular e).image Fin.rev := by
    ext i
    constructor
    · intro h
      exact mem_image.mpr ⟨i.rev,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        Fin.rev_rev i⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change e j.rev.rev ∈ singular W b
    rw [Fin.rev_rev]
    exact (mem_filter.mp hj).2
  rw [he,card_image_of_injective _ hi]

end RankCompetition.NR01.Odd.Cubic
