module

public import ProjectiveSections.Dominate

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing MvPolynomial

variable {K σ : Type} [Field K] {A R : Subring K} {I : Ideal R} {B : ValuationSubring K}
  {x : σ → A}

def Interpolates (I : Ideal R) (x : σ → A) : Prop :=
  ∀ a : σ → R, ∃ (B : ValuationSubring K) (e : Extension R I B)
    (u : A ≤ B.toSubring), ∀ i, reduceAt u (x i) = reduceAt e.base (a i)

lemma residual_eval {a : σ → R} (inc : R ≤ A) (e : Extension R I B)
    (u : A ≤ B.toSubring) (same : ∀ i, reduceAt u (x i) = reduceAt e.base (a i))
    (p : MvPolynomial σ R) :
    reduceAt u (eval₂Hom (Subring.inclusion inc) x p) =
      constants e (eval (fun i => Ideal.Quotient.mk I (a i)) (MvPolynomial.map
        (Ideal.Quotient.mk I) p)) := by
  have id : (reduceAt u).comp (eval₂Hom (Subring.inclusion inc) x) =
      (constants e).comp ((eval (fun i => Ideal.Quotient.mk I (a i))).comp
        (MvPolynomial.map (Ideal.Quotient.mk I))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,eval₂Hom_C,map_C,eval_C,constants_mk]
      rfl
    intro i
    simp only [RingHom.comp_apply,eval₂Hom_X',map_X,eval_X,constants_mk,same]
  exact DFunLike.congr_fun id p

lemma in_kernel (inc : R ≤ A) (e : Extension R I B)
    (u : A ≤ B.toSubring) : I.map (Subring.inclusion inc) ≤ RingHom.ker (reduceAt u) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  exact RingHom.mem_ker.mpr ((reduce_zero u _).mpr (e.vanish _ hr))

theorem dense [I.IsMaximal] [Infinite (R ⧸ I)] (inc : R ≤ A) (h : Interpolates I x)
    (p : MvPolynomial σ R)
    (small : eval₂Hom (Subring.inclusion inc) x p ∈ I.map (Subring.inclusion inc)) :
    MvPolynomial.map (Ideal.Quotient.mk I) p = 0 := by
  apply MvPolynomial.funext
  intro a
  choose b hb using fun i => Ideal.Quotient.mk_surjective (a i)
  obtain ⟨B,e,u,eq⟩ := h b
  have vanish := RingHom.mem_ker.mp (in_kernel inc e u small)
  rw [residual_eval inc e u eq,show (fun i => Ideal.Quotient.mk I (b i)) = a from funext hb]
    at vanish
  exact constants_inj e (by rw [vanish,map_zero,map_zero])

end
end MultiplicationBudget.ProjectiveSections
