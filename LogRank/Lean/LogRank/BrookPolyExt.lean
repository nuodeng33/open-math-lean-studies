module

public import LogRank.BrookPoly
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem Within.on_line (hf : Within k F) (a b : I → ℂ) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, F (fun i => a i+z*b i) = p.eval z := by
  refine hf.by_letter (fun _ U => ∃ p : Polynomial ℂ,
    ∀ z : ℂ, U (fun i => a i+z*b i) = p.eval z) ?_ ?_ ?_
  · exact fun _ c => ⟨Polynomial.C (c:ℂ),fun z => (Polynomial.eval_C).symm⟩
  · intro _ U V _ _ hu hv
    obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq⟩ := hv
    exact ⟨p+q,fun z => by rw [Pi.add_apply,hp,hq,Polynomial.eval_add]⟩
  intro _ U i _ hu
  obtain ⟨p,hp⟩ := hu
  refine ⟨(Polynomial.C (a i)+Polynomial.X * Polynomial.C (b i))*p,fun z => ?_⟩
  simp only [Pi.mul_apply,variableAt,hp,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X]

theorem Within.real_ext (hf : Within k F) (hg : Within m G)
    (he : ∀ x : I → ℝ, F (fun i => (x i:ℂ)) = G (fun i => (x i:ℂ))) :
    F = G := by
  funext g
  let a (i : I) := ((g i).re:ℂ)
  let b (i : I) := ((g i).im:ℂ)
  obtain ⟨p,hp⟩ := hf.on_line a b
  obtain ⟨q,hq⟩ := hg.on_line a b
  have hpq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨x,rfl⟩
    change p.eval (x:ℂ) = q.eval (x:ℂ)
    rw [← hp,← hq]
    simpa only [Complex.ofReal_add,Complex.ofReal_mul] using
      he (fun i => (g i).re + x*(g i).im)
  have hi : (fun i => a i + Complex.I*b i) = g := by
    funext i
    rw [mul_comm]
    exact Complex.re_add_im _
  rw [hpq] at hp
  exact (show F g = q.eval Complex.I by rw [← hp,hi]).trans
    (by rw [← hq,hi])

end LogRank.Square.Fast.Brook
