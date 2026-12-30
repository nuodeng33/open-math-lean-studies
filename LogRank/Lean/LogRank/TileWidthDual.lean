module

public import LogRank.TileShort
public import LogRank.TileSample
public import LogRank.TilePrice

/-! At the attained normalized minimum the coordinate samples, scaled by
that minimum, generate a weakly stable integer subgroup. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Module
open scoped Classical

variable {X : Type} [Fintype X] {V P : Submodule ℝ (EuclideanSpace ℝ X)}
  {l : ℝ} {n : ℕ}

private theorem width_dual_pair (a : P) (ha : integral (a : EuclideanSpace ℝ X))
    (y : P) (hy : y ∈ Submodule.span ℤ (Set.range (fun i => l • sample P i))) :
    ∃ t : ℤ, inner ℝ y a = l*(t:ℝ) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨t,ht⟩ := ha i
    exact ⟨t,(real_inner_smul_left (sample P i) a l).trans
      (congrArg (fun r : ℝ => l*r) ((sample_eval P i a).trans ht))⟩
  | zero => exact ⟨0,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u,hu⟩ := hy
    obtain ⟨v,hv⟩ := hz
    exact ⟨u+v,by rw [inner_add_left,hu,hv,Int.cast_add,mul_add]⟩
  | smul a y _ h =>
    obtain ⟨u,hu⟩ := h
    exact ⟨a*u,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hu,Int.cast_mul]; ring⟩

theorem width_sample_weak (hl : 0 < l) (hw : width V l)
    (b : Fin n → EuclideanSpace ℝ X) (hi : LinearIndependent ℝ b)
    (hv : ∀ j, b j ∈ V) (hb : ∀ j, integral (b j)) (he : mass b = l^n) :
    let P := Submodule.span ℝ (Set.range b)
    Weak (Submodule.span ℤ (Set.range (fun i => l • sample P i))) := by
  intro P k u hu hu'
  let f : P →ₗ[ℝ] P := l⁻¹ • LinearMap.id
  have hf : Function.Injective f := smul_right_injective P (inv_ne_zero hl.ne')
  have hli := hu'.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hpair (i j) :
      ∃ t : ℤ, inner ℝ ((f ∘ u) i : EuclideanSpace ℝ X) (b j) = t := by
    let a : P := ⟨b j,Submodule.subset_span (Set.mem_range_self j)⟩
    obtain ⟨t,ht⟩ := width_dual_pair a (hb j) (u i) (hu i)
    refine ⟨t,(real_inner_smul_left (u i) a l⁻¹).trans ?_⟩
    rw [ht,inv_mul_cancel_left₀ hl.ne']
  have h := short_dual_exact V hl hw b hi hv hb he (f ∘ u) hpair hli
  simpa only [Function.comp_apply,f,LinearMap.smul_apply,LinearMap.id_apply,
    smul_inv_smul₀ hl.ne'] using h

end LogRank.Tile
