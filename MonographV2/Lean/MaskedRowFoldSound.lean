import MaskedPrefixRun
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {n K N:ℕ}

/-- An exact masked linear row fold over already sound graph nodes.
The accumulation certificate gives only exact local interval field
identities and the integer omitted-H bound. The real Taylor valuation
and the same shared noise vector are preserved. -/
theorem masked_row_fold_sound {M:Finset (Fin n×Fin n)} {S:ℤ}
    (hS:0<S) (v:Fin n→ℝ) (u:Fin K→ℝ)
    (A D:ℕ→DyadicJet (Fin n) (Fin K)) (ar dr:ℕ→ℤ)
    (x:ℕ→TaylorModel (Fin n) (Fin K)) (C:ℕ→DyadicIvl)
    (c y:ℕ→ℝ) (m0: TaylorModel (Fin n) (Fin K))
    (h0:MaskedSound M (A 0) (ar 0) S m0) (he0:m0.eval v u=0)
    (hx:∀ j,j<N→MaskedSound M (D j) (dr j) S (x j))
    (he:∀ j,j<N→(x j).eval v u=y j)
    (hc:∀ j,j<N→(C j).Holds S (c j))
    (hA:∀ j,j<N→MaskedFieldsEq M (A (j+1)) ((A j).add ((D j).scale S (C j))))
    (hr:∀ j,j<N→ar (j+1)=ar j+maskedScaleRest (C j) (dr j) S):
    ∃ m,MaskedSound M (A N) (ar N) S m∧
      m.eval v u=∑ j∈Finset.range N,c j*y j:=by
  have hgo:∀ p,p≤N→∃ m,MaskedSound M (A p) (ar p) S m∧
      m.eval v u=∑ j∈Finset.range p,c j*y j:=by
    intro p
    induction p with
    | zero =>
      intro _
      exact ⟨m0,h0,by simpa using he0⟩
    | succ p ih =>
      intro hp
      have hp':p<N:=by omega
      obtain ⟨m,hm,hme⟩:=ih (by omega)
      refine ⟨m.add ((x p).smul (c p)),?_,?_⟩
      · rw [hr p hp']
        exact maskedSound_transfer (hA p hp')
          (masked_add_sound hS hm (masked_scale_sound hS (hc p hp') (hx p hp')))
      · rw [TaylorModel.add_eval,TaylorModel.smul_eval,hme,he p hp',Finset.sum_range_succ]
  exact hgo N le_rfl

/-- Consume the last actual subtraction and the strict integer row bound.
No assumption of a correct external evaluator enters the proof: the
caller must give the verified exact accumulation field and rest equalities. -/
theorem masked_row_final_strict {M:Finset (Fin n×Fin n)} {S:ℤ}
    (hS:0<S) (v:Fin n→ℝ) (u:Fin K→ℝ) (hv:∀ j,|v j|≤1) (hu:∀ j,|u j|≤1)
    (A T F:DyadicJet (Fin n) (Fin K)) (ar tr fr:ℤ)
    (m t: TaylorModel (Fin n) (Fin K)) (Y R:ℝ)
    (hm:MaskedSound M A ar S m) (ht:MaskedSound M T tr S t)
    (hme:m.eval v u=Y) (hte:t.eval v u=R)
    (hF:MaskedFieldsEq M F (A.add (T.scale S ⟨-S,-S⟩)))
    (hfr:fr=ar+maskedScaleRest ⟨-S,-S⟩ tr S)
    (rnum rden:ℤ) (hden:0<rden)
    (hbound:maskedTotalBound M F fr*rden<S*rnum):
    |Y-R|<(rnum:ℝ)/rden:=by
  have hneg:(⟨-S,-S⟩:DyadicIvl).Holds S (-1):=by simp [DyadicIvl.Holds]
  let z:=m.add (t.smul (-1))
  have hz:MaskedSound M F fr S z:=by
    rw [hfr]
    exact maskedSound_transfer hF (masked_add_sound hS hm (masked_scale_sound hS hneg ht))
  have hze:z.eval v u=Y-R:=by
    rw [show z=m.add (t.smul (-1)) from rfl,TaylorModel.add_eval,TaylorModel.smul_eval,hme,hte]
    ring
  have h:=masked_strict_row hS hden hz v u hv hu hbound
  simpa only [hze] using h

#print axioms masked_row_fold_sound
#print axioms masked_row_final_strict
end
end ChapterSixVolume
