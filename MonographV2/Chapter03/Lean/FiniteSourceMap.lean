import FiniteSourceFactor
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {T E:Type} [CommRing T] [Algebra ℚ T]
  [Field E] [Algebra ℚ E]
def normalizedSourceMap (x:Fin 31→T) (t:T) : PolySource→+*T :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval x).toRingHom t
lemma normalizedSourceMap_C (x:Fin 31→T) (t:T) (a:P31) :
    normalizedSourceMap x t (C a)=MvPolynomial.aeval x a := by simp [normalizedSourceMap]
lemma normalizedSourceMap_X (x:Fin 31→T) (t:T) :
    normalizedSourceMap x t X=t := by simp [normalizedSourceMap]
lemma normalizedSourceMap_residue (x:Fin 31→T) (t:T)
    (q:T→ₐ[ℚ]E) (ht:q t=0) :
    q.toRingHom.comp (normalizedSourceMap x t)=
      (MvPolynomial.aeval (q ∘ x)).toRingHom.comp (evalRingHom 0) := by
  apply Polynomial.ringHom_ext
  · intro a
    change q (normalizedSourceMap x t (C a))=MvPolynomial.aeval (q ∘ x) ((C a:PolySource).eval 0)
    rw [normalizedSourceMap_C,eval_C,←AlgHom.comp_apply,MvPolynomial.comp_aeval]
    rfl
  · change q (normalizedSourceMap x t X)=MvPolynomial.aeval (q ∘ x) ((X:PolySource).eval 0)
    rw [normalizedSourceMap_X,ht,eval_X,map_zero]

variable [IsLocalRing T]

theorem normalized_finite_source_factor (f:Fin 31→PolySource) (x:Fin 31→T) (t:T)
    (q:T→ₐ[ℚ]E) (hq:Function.Surjective q) (ht:q t=0)
    (hy:Function.Injective ((MvPolynomial.aeval (q ∘ x)).toRingHom.comp (familySpecial f))) :
    ∃ k:FiniteCenterRing→+*T, IsLocalHom k ∧
      ∀ p:PolySource,k (sourceToDVR p)=normalizedSourceMap x t p := by
  have hi := special_reduction_injective f (MvPolynomial.aeval (q ∘ x)) hy
  let s:=normalizedSourceMap x t
  have hk := IsLocalRing.ker_eq_maximalIdeal q.toRingHom hq
  have hu : ∀ p:PolySource,p.eval 0≠0→IsUnit (s p) := by
    intro p hp
    have H := DFunLike.congr_fun (normalizedSourceMap_residue x t q ht) p
    change q (s p)=MvPolynomial.aeval (q ∘ x) (p.eval 0) at H
    by_contra h
    have hmem : s p∈IsLocalRing.maximalIdeal T:=h
    rw [←hk] at hmem
    change q (s p)=0 at hmem
    rw [H] at hmem
    exact hp (hi (hmem.trans (map_zero _).symm))
  refine ⟨finiteSourceFactor s hu,finiteSourceFactor_local s hu ?_,finiteSourceFactor_poly s hu⟩
  rw [normalizedSourceMap_X,←hk]
  exact ht

#print axioms normalized_finite_source_factor
end
end MultiplicationBudget.BReflection.Semilinear
