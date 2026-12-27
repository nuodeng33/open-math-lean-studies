import QuarterRankDVR
import PencilActualMap
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.BReflection.QuarterRank
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.AffineB MultiplicationBudget.OrderedB MultiplicationBudget.BReflection MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
variable {T E:Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
 [Algebra ℚ T] [Field E] [Algebra ℚ E]

/-- At a true finite good prime, the second pencil's finite unscaled coordinates
are sufficient for normalized coordinates to lie in the same DVR. This is the
coordinate transport of the original second quarter-rank theorem. -/
theorem second_rank_physical (i:T→ₐ[ℚ]PencilSource) (hi:Function.Injective i)
    (b:PencilBase→+*T) (hb:i.toRingHom.comp b=baseEmbedding familyTwo familyTwo_injective)
    (g:T≃+*T) (hg:∀ x, i (g x)=fractionSign P31 (i x))
    (Q:T→ₐ[ℚ]E) (hQ:∀ x,Q (g x)=Q x)
    (π:T) (hπ:Irreducible π) (hqπ:Q π=0)
    (z:Labels T) (hz:∀ j,i (z j)=scale src₂ trueParam trueNormalized j) :
    ∃ x:Labels T,∀ j,i (x j)=trueNormalized j := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let t:=b X
  let y:Labels T:=fun j=>b (C (algebraMap P31 (L 31) (MvPolynomial.X j)))
  have ht : i t=trueParam := by
    exact (DFunLike.congr_fun hb X).trans (baseEmbedding_X _ _)
  have ht0 : t≠0 := by
    intro H
    have : trueParam=0:=by rw [←ht,H,map_zero]
    exact X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (this.trans (map_zero _).symm))
  have hy : ∀ j,i (y j)=trueLabels familyTwo familyTwo_injective j:=fun j=>DFunLike.congr_fun hb _
  have hodd : ∀ j:Fin 31,21≤j.val→Q (z j)=0 := by
    intro j hj
    have hneg : g (z j)= -z j := by
      apply hi
      rw [hg,map_neg,hz]
      have hs:src₂ j%2=1 := by unfold src₂ color; split_ifs <;> first | decide | omega
      simp only [scale,hs,pow_one,map_mul,trueNormalized_sign,trueParam_sign,mul_neg]
    have H:=hQ (z j)
    rw [hneg,map_neg] at H
    exact CharZero.neg_eq_self_iff.mp H
  have hF:G₀ z=scale dst₂ t y := by
    funext j
    apply hi
    have H:=congrFun true_unscaledTwo j
    have hiF:=map_G i.toRingHom z
    have hzi:i.toRingHom∘z=scale src₂ trueParam trueNormalized := funext hz
    rw [hzi] at hiF
    change i (G₀ z j)=i (y j*t^(dst₂ j%2))
    calc
      i (G₀ z j)=G₀ (scale src₂ trueParam trueNormalized) j := congrFun hiF j
      _=i (y j*t^(dst₂ j%2)) := by rw [map_mul,map_pow,hy,ht];exact H
  let l : L 31→+*E:=Q.toRingHom.comp (b.comp (C:L 31→+*PencilBase))
  let lA : L 31→ₐ[ℚ]E := {l with commutes':=fun r=>DFunLike.congr_fun (Subsingleton.elim (l.comp (algebraMap ℚ (L 31))) (algebraMap ℚ E)) r}
  let a : P31→ₐ[ℚ]L 31:=IsScalarTower.toAlgHom ℚ P31 (L 31)
  have hlabel : AlgebraicIndependent ℚ (Q ∘ y) := by
    apply algebraicIndependent_iff_injective_aeval.2
    have H : MvPolynomial.aeval (Q∘y)=lA.comp a := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [MvPolynomial.aeval_X]
      rfl
    rw [H]
    exact l.injective.comp (IsFractionRing.injective _ _)
  have Hgen:AlgebraicIndependent ℚ (fun j:Fin 16=>Q (y (fixedIndex j))):=hlabel.comp fixedIndex fixedIndex_inj
  obtain ⟨x,hx⟩:=second_rank_dvr_division Q.toRingHom π t hπ hqπ ht0 z y hodd hF Hgen
  refine ⟨x,fun j=>?_⟩
  have H:=congrArg i (congrFun hx j)
  change i (x j*t^(src₂ j%2))=i (z j) at H
  rw [map_mul,map_pow,ht,hz] at H
  have htp : trueParam≠0 := fun H=>X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (H.trans (map_zero _).symm))
  exact mul_right_cancel₀ (pow_ne_zero _ htp) H

#print axioms second_rank_physical
end
end MultiplicationBudget.BReflection.Semilinear
