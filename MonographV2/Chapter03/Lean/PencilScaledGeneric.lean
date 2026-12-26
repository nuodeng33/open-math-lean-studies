import PencilAugmented
open Polynomial
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {E:Type} [Field E] [Algebra ℚ E]

lemma aug_familyOne_eval (z:Fin 32→E) (i:Fin 31) :
    pointEval (augFamily familyOne) z i.succ =
      scaledMap₁ (z 0) (fun j:Fin 31=>z j.succ) i := by
  rw [augPoint_succ]
  let f : P31→+*E := (MvPolynomial.aeval (fun j:Fin 31=>z j.succ)).toRingHom
  have hx : f ∘ (MvPolynomial.X:Fin 31→P31)=fun j=>z j.succ := by
    funext j;exact MvPolynomial.aeval_X _ _
  have h := map_family₁ f (MvPolynomial.X:Fin 31→P31) i
  rw [hx] at h
  change (familyOne i).eval₂ f (z 0)=_
  change (family₁ (MvPolynomial.X:Fin 31→P31) i).eval₂ f (z 0)=_
  rw [←eval_map,h]
  rfl
lemma aug_familyTwo_eval (z:Fin 32→E) (i:Fin 31) :
    pointEval (augFamily familyTwo) z i.succ =
      scaledMap₂ (z 0) (fun j:Fin 31=>z j.succ) i := by
  rw [augPoint_succ]
  let f : P31→+*E := (MvPolynomial.aeval (fun j:Fin 31=>z j.succ)).toRingHom
  have hx : f ∘ (MvPolynomial.X:Fin 31→P31)=fun j=>z j.succ := by
    funext j;exact MvPolynomial.aeval_X _ _
  have h := map_family₂ f (MvPolynomial.X:Fin 31→P31) i
  rw [hx] at h
  change (familyTwo i).eval₂ f (z 0)=_
  change (family₂ (MvPolynomial.X:Fin 31→P31) i).eval₂ f (z 0)=_
  rw [←eval_map,h]
  rfl

lemma independent_tail_scale (c:Level) (y:Fin 32→E) (hy:AlgebraicIndependent ℚ y) :
    AlgebraicIndependent ℚ (scale c (y 0) (fun i:Fin 31=>y i.succ)) := by
  let t:=y 0
  let tail : Fin 31→E:=fun i=>y i.succ
  let u : Fin 1→E:=fun _=>t
  let k := IntermediateField.adjoin ℚ (Set.range u)
  let tk:k:=⟨t,IntermediateField.subset_adjoin _ _ ⟨0,rfl⟩⟩
  let embed : Fin 31 ⊕ Fin 1→Fin 32:=Sum.elim Fin.succ (fun _=>0)
  have hemb : Function.Injective embed := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (Fin.succ_injective _ h)
    · exact (Fin.succ_ne_zero _ h).elim
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hsum : AlgebraicIndependent ℚ (Sum.elim tail u) := by
    have H:=hy.comp embed hemb
    change AlgebraicIndependent ℚ (y ∘ embed) at H
    have he : y ∘ embed=Sum.elim tail u := by funext i;cases i <;> rfl
    rwa [he] at H
  have ht : t≠0 := by
    intro h
    exact (hy.ne_zero (0:Fin 32)) h
  have hk : tk≠0 := by intro h;apply ht;exact congrArg Subtype.val h
  have htind : AlgebraicIndependent k tail :=
    (IntermediateField.algebraicIndependent_adjoin_iff).mpr (AlgebraicIndependent.sumElim_iff.mp hsum).2
  let z := scale c t tail
  let polys : Fin 31→MvPolynomial (Fin 31) k :=
    fun i=>MvPolynomial.C (tk⁻¹^(c i%2))*MvPolynomial.X i
  have hback : (fun i=>MvPolynomial.aeval z (polys i))=tail := by
    funext i
    simp only [polys,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,map_pow,map_inv₀,scale,z]
    change t⁻¹^(c i%2)*(tail i*t^(c i%2))=tail i
    rw [←mul_assoc,mul_comm (t⁻¹^(c i%2)) (tail i),mul_assoc,←mul_pow,inv_mul_cancel₀ ht,one_pow,mul_one]
  have hz := preimage_independent z polys (by rw [hback];exact htind)
  exact hz.restrictScalars (algebraMap ℚ k).injective

#print axioms aug_familyOne_eval
#print axioms aug_familyTwo_eval
#print axioms independent_tail_scale
end
end MultiplicationBudget.BReflection.Semilinear
