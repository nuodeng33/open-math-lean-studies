import KSFinalYShuffle

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))


variable (W : Set (Four N))

def linearDepth := Submodule.span ℚ {M : Op N | M∈free C hc H ∨
  ∃ p∈W, ∃ a∈free C hc H, ∃ b∈free C hc H, M=a*(measure C hc p*b)}

def tier := products C hc H ⊔ orbit H W

theorem no_cost {M : Op N} (h : M∈free C hc H) : M∈linearDepth C hc H W :=
  Submodule.subset_span (Or.inl h)

theorem entry_allow (a b : Mat N) (ha : a∈H) (hb : b∈H) :
    sandwich a b ∈ free C hc H := by
  have h₁ : LinearMap.mulLeft ℚ a ∈free C hc H :=
    Algebra.subset_adjoin (show _∈primitive C hc H from
      Or.inr (Or.inr ⟨a,ha,Or.inl rfl⟩))
  have h₂ : LinearMap.mulRight ℚ b ∈free C hc H :=
    Algebra.subset_adjoin (show _∈primitive C hc H from
      Or.inr (Or.inr ⟨b,hb,Or.inr rfl⟩))
  exact (free C hc H).mul_mem h₂ h₁

theorem decode_slot (hρ : invariant C hc H) (hp : ∀ p∈W, Alt p) {q : Four N}
    (h : q∈orbit H W) : q∈(linearDepth C hc H W).map (kernel C) := by
  have hm : orbit H W ≤ (linearDepth C hc H W).map (kernel C) := by
    apply Submodule.span_le.mpr
    rintro q ⟨p,hp',a,ha,b,hb,c,hc',d,hd,rfl⟩
    let J := adjoint C hc
    let R := sandwich (J.ρ a) b
    let S := sandwich d (J.ρ c)
    have hr := entry_allow C hc H (J.ρ a) b (hρ a ha) hb
    have hs := entry_allow C hc H d (J.ρ c) hd (hρ c hc')
    refine ⟨R*(measure C hc p*S),Submodule.subset_span
      (Or.inr ⟨p,hp',R,hr,S,hs,rfl⟩),?_⟩
    unfold R S J
    rw [all_slots C hc,Adjoint.involutive,Adjoint.involutive,kernel_read C hc (hp p hp')]
  exact hm h

theorem alt_on_orbit (hρ : invariant C hc H) (hp : ∀ p∈W, Alt p) {q : Four N}
    (h : q∈orbit H W) : measure C hc (alt q) ∈linearDepth C hc H W := by
  obtain ⟨M,hM,he⟩ := decode_slot C hc H W hρ hp (alt_closed H W hp h)
  have hh : M=measure C hc (alt q) :=
    ker_inj C (he.trans (kernel_read C hc (show Alt (alt q) from alt_alternating q)).symm)
  exact hh ▸ hM

theorem tier_suffices (hρ : invariant C hc H) (hp : ∀ p∈W, Alt p) {q : Four N}
    (ha : Alt q) (h : q∈tier C hc H W) :
    measure C hc q ∈linearDepth C hc H W := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  have h₀ : measure C hc u∈linearDepth C hc H W :=
    no_cost C hc H W (product_free C hc H hu)
  have hh : Alt u := by
    have hle : products C hc H ≤ alternating N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨P,Q,⟨a,_,he,rfl⟩,⟨b,_,hb,rfl⟩,rfl⟩
      have hz := alt_alternating (simple (C.val*a) (C.val*b))
      rw [alt_simple,skewPart,skewPart,skew_axis C hc a he,skew_axis C hc b hb] at hz
      have hc' : blade (C.val*a- -(C.val*a)) (C.val*b- -(C.val*b)) =
          (4:ℚ) • blade (C.val*a) (C.val*b) := by
        funext i j k l
        simp only [blade,halfWedge,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
          Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
        ring
      rw [hc'] at hz
      have ht := (alternating N).smul_mem (4:ℚ)⁻¹ hz
      rwa [inv_smul_smul₀ (by norm_num : (4:ℚ)≠0)] at ht
    exact hle hu
  have hv' : Alt v := by
    have ht := (alternating N).sub_mem (show u+v ∈ alternating N from ha)
      (show u ∈ alternating N from hh)
    rw [add_sub_cancel_left] at ht
    exact ht
  have he := alt_on_orbit C hc H W hρ hp hv
  rw [hv'.value] at he
  change readMap C hc ((24:ℚ) • v)∈_ at he
  rw [map_smul] at he
  have hc' := (linearDepth C hc H W).smul_mem (24:ℚ)⁻¹ he
  rw [inv_smul_smul₀ (by norm_num : (24:ℚ)≠0)] at hc'
  change readMap C hc (u+v)∈_
  rw [map_add]
  exact (linearDepth C hc H W).add_mem h₀ hc'

end Layer
end
end KSFinal
