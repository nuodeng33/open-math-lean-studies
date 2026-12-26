module

public import ProjectiveSections.Density

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing MvPolynomial

variable {K σ : Type} [Field K] {A R : Subring K} {I : Ideal R} {B : ValuationSubring K}
  {x : σ → A}

def Independent (e : Extension R I B) (y : σ → ResidueField B) : Prop :=
  let _ := (constants e).toAlgebra
  AlgebraicIndependent (R ⧸ I) y

lemma independent_iff (inc : R ≤ A) (e : Extension R I B)
    (u : A ≤ B.toSubring) (x : σ → A) :
    Independent e (fun i => reduceAt u (x i)) ↔
    ∀ p : MvPolynomial σ R, reduceAt u (eval₂Hom (Subring.inclusion inc) x p) = 0 →
      MvPolynomial.map (Ideal.Quotient.mk I) p = 0 := by
  let _ := (constants e).toAlgebra
  let y := fun i => reduceAt u (x i)
  have eq : (reduceAt u).comp (eval₂Hom (Subring.inclusion inc) x) =
      (aeval y : MvPolynomial σ (R ⧸ I) →ₐ[R ⧸ I] ResidueField B).toRingHom.comp
        (MvPolynomial.map (Ideal.Quotient.mk I)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,eval₂Hom_C,map_C,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,aeval_C]
      rfl
    intro i
    simp only [RingHom.comp_apply,eval₂Hom_X',map_X,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,aeval_X,y]
  have value (p : MvPolynomial σ R) :
      reduceAt u (eval₂Hom (Subring.inclusion inc) x p) =
        aeval y (MvPolynomial.map (Ideal.Quotient.mk I) p) := DFunLike.congr_fun eq p
  change AlgebraicIndependent (R ⧸ I) y ↔ _
  rw [algebraicIndependent_iff]
  simp only [value]
  constructor
  · exact fun h p => h _
  intro h p
  obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective p
  exact h q

theorem generic [I.IsMaximal] [Infinite (R ⧸ I)] (inc : R ≤ A) (h : Interpolates I x) :
    ∃ (B : ValuationSubring K) (e : Extension R I B) (u : A ≤ B.toSubring),
      Independent e (fun i => reduceAt u (x i)) := by
  let f := eval₂Hom (Subring.inclusion inc) x
  let T := (nonZeroDivisors (MvPolynomial σ (R ⧸ I))).comap
    (MvPolynomial.map (Ideal.Quotient.mk I)).toMonoidHom
  let J := I.map (Subring.inclusion inc)
  have dis : Disjoint (↑J : Set A) (T.map f.toMonoidHom) := by
    rw [Set.disjoint_left]
    rintro _ hj ⟨p,hp,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mp hp (dense inc h p hj)
  obtain ⟨Q,prime,sub,sep⟩ := Ideal.exists_le_prime_disjoint J _ dis
  obtain ⟨O,into,exactly⟩ := dominate Q
  have ext : Extension R I O := ⟨inc.trans into,fun r hr =>
    (exactly (Subring.inclusion inc r)).mpr (sub (Ideal.mem_map_of_mem _ hr))⟩
  refine ⟨O,ext,into,(independent_iff inc ext into x).mpr ?_⟩
  intro p eq
  by_contra nonzero
  have mem : f p ∈ Q := (exactly (f p)).mp ((reduce_zero into _).mp eq)
  exact Set.disjoint_left.mp sep mem ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr nonzero,rfl⟩

end
end MultiplicationBudget.ProjectiveSections
