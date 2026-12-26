module

public import RankCompetition.TR05.MovingSpan
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
A generic leading coefficient survives along every perturbation
with the prescribed initial velocity. Coefficients are polynomials
in the parameters in the sense of StructureCompetition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence


variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

open Polynomial

theorem expand {f : V → ℝ} (hf : IsPoly f) {u v : X → V}
    (hu : PMap u) (hv : PMap v) :
    ∃ p : Polynomial (PolyRing X), ∀ z (s : ℝ),
      f (u z + s • v z) = p.eval₂ (point z) s := by
  induction hf with
  | const a =>
    refine ⟨C ⟨fun _ => a,IsPoly.const a⟩,?_⟩
    intro z s
    rw [eval₂_C];rfl
  | linear l =>
    let a : PolyRing X := ⟨_,hu l⟩
    let b : PolyRing X := ⟨_,hv l⟩
    refine ⟨C a + Polynomial.X * C b,?_⟩
    intro z s
    rw [eval₂_add,eval₂_X_mul,eval₂_C,eval₂_C,map_add,map_smul,smul_eq_mul,mul_comm s]
    rfl
  | add _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨p+q,fun z s => by simp only [hp,hq,eval₂_add]⟩
  | mul _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨p*q,fun z s => by simp only [hp,hq,eval₂_mul]⟩

variable [FiniteDimensional ℝ X]

theorem approach {c : ℝ → X} {z : X} (hc : Tendsto c (𝓝[≠] 0) (𝓝 z))
    (p : Polynomial (PolyRing X)) :
    Tendsto (fun s => p.eval₂ (point (c s)) s) (𝓝[≠] 0)
      (𝓝 (p.eval₂ (point z) 0)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    exact ((poly_smooth (f:=a.val) a.property).continuous.tendsto z).comp hc
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial n a ih =>
    simp only [pow_succ,← mul_assoc,eval₂_mul_X]
    exact ih.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

theorem persistent {f : V → ℝ} (hf : IsPoly f) {u v : X → V}
    (hu : PMap u) (hv : PMap v) (hn : ∃ a, f (u a + v a) ≠ 0) :
    Group.General (fun z =>
      ∀ c : ℝ → X, Tendsto c (𝓝[≠] 0) (𝓝 z) →
        ∀ᶠ s in 𝓝[≠] (0:ℝ), f (u (c s) + s • v (c s)) ≠ 0) := by
  obtain ⟨p,hp⟩ := expand hf hu hv
  have hne : p ≠ 0 := by
    rintro h
    obtain ⟨a,ha⟩ := hn
    have hh := hp a 1
    rw [h,one_smul,eval₂_zero] at hh
    exact ha hh
  obtain ⟨q,hq,h₀⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hne 0
  rw [map_zero,sub_zero] at hq h₀
  have hx : q.coeff 0 ≠ 0 := fun h => h₀ (X_dvd_iff.mpr h)
  have he : ∃ x, (q.coeff 0).val x ≠ 0 := by
    by_contra! hw
    exact hx (Subtype.ext (funext hw))
  refine ⟨_,(q.coeff 0).property,he,?_⟩
  intro z hz c hc
  have hq0 : q.eval₂ (point z) 0 ≠ 0 := by rw [eval₂_at_zero];exact hz
  filter_upwards [(approach hc q).eventually (isOpen_ne.mem_nhds hq0),
    self_mem_nhdsWithin] with s h hs
  rw [hp,hq,eval₂_mul,eval₂_X_pow]
  exact mul_ne_zero (pow_ne_zero _ (show s ≠ 0 from hs)) h

end RankCompetition.TR05.Confluence
