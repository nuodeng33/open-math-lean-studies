module

public import LogRank.LiftPull

/-! Sums of evaluations determine multiaffine tests on their entire spans. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

variable [Fintype I] [Fintype Z]

/-- Equality on sums transfers to arbitrary slots from the span of the individual
evaluations. The two alphabets and their lengths can differ. -/
theorem transport_sum {X : Type} (z : X → Z → ℝ) (w : X → I → ℝ)
    (T : (Key Z d → ℝ) →ₗ[ℝ] (Key I b → ℝ))
    (hT : ∀ x, T (Jet.eval (z x)) = Jet.eval (w x))
    (P : Key Z d → ℝ) (Q : Key I b → ℝ) (u : Z → ℝ) (v : I → ℝ)
    (he : ∀ x : Fin t → X, Jet.eval (u + ∑ i, z (x i)) ⬝ᵥ P =
        Jet.eval (v + ∑ i, w (x i)) ⬝ᵥ Q)
    (H : Fin t → Key Z d → ℝ)
    (hh : ∀ i, H i ∈ Submodule.span ℝ (Set.range fun x => Jet.eval (z x))) :
    mix (Jet.eval u) (mixChain H) ⬝ᵥ P =
      mix (Jet.eval v) (mixChain (fun i => T (H i))) ⬝ᵥ Q := by
  induction t generalizing u v with
  | zero =>
    simpa only [mixChain,mix_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      using he (Fin.elim0)
  | succ t ih =>
    let U := fun i : Fin t => H i.succ
    have hslot : ∀ a ∈ Submodule.span ℝ (Set.range fun x => Jet.eval (d := d) (z x)),
        mix (mix (Jet.eval u) a) (mixChain U) ⬝ᵥ P =
          mix (mix (Jet.eval v) (T a)) (mixChain (fun i => T (U i))) ⬝ᵥ Q := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x,rfl⟩ := ha
        rw [hT,show mix (Jet.eval (d := d) u) (Jet.eval (z x)) = Jet.eval (u+z x)
          from cut_eval _ _,show mix (Jet.eval (d := b) v) (Jet.eval (w x)) = Jet.eval (v+w x)
          from cut_eval _ _]
        apply ih _ _ _ U (fun i => hh i.succ)
        intro y
        simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_assoc]
          using he (Fin.cons x y)

      | zero => rw [map_zero,mix_zero',mix_zero',mix_zero,mix_zero,zero_dotProduct,zero_dotProduct]
      | add a b _ _ ha hb =>
        rw [map_add,mix_add',mix_add',mix_add,mix_add,add_dotProduct,add_dotProduct,ha,hb]
      | smul c a _ ha =>
        rw [map_smul,mix_smul',mix_smul',mix_smul,mix_smul,smul_dotProduct,smul_dotProduct,ha]
    rw [mixChain,mixChain,← mix_assoc,← mix_assoc]
    exact hslot _ (hh 0)

end LogRank.NilTest
