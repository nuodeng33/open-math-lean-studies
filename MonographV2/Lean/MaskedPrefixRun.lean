import MaskedPrefixSound
import DyadicJetBounds
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {n K:ℕ}

/-- A local certified actual DAG step, with arbitrary old noise/models.
Numeric witnesses are checked independently for each graph operation,
not by reducing one large evaluator. -/
def MaskedStepSound (M:Finset (Fin n×Fin n))
    (D:ℕ→DyadicJet (Fin n) (Fin K)) (rest:ℕ→ℤ) (S:ℤ)
    (active:ℕ→Prop) (target:ℕ→ℝ) (p next after:ℕ)
    (v:Fin n→ℝ):Prop:=
  ∀ u models,MaskedPrefixInvariant M D rest S active target p next v u models→
    ∃ u' models',MaskedPrefixInvariant M D rest S active target (p+1) after v u' models'

/-- Composition of individually verified node certificates. The fresh
index sequence is explicit certificate data; each local step verifies its
actual change. This theorem makes all node data reusable across boxes. -/
theorem maskedPrefix_run (M:Finset (Fin n×Fin n))
    (D:ℕ→DyadicJet (Fin n) (Fin K)) (rest:ℕ→ℤ) (S:ℤ)
    (active:ℕ→Prop) (target:ℕ→ℝ) (N:ℕ) (fresh:ℕ→ℕ)
    (h0:fresh 0=0) (v:Fin n→ℝ)
    (hsteps:∀ p,p<N→MaskedStepSound M D rest S active target p (fresh p) (fresh (p+1)) v):
    ∃ u models,MaskedPrefixInvariant M D rest S active target N (fresh N) v u models:=by
  have hgo:∀ p,p≤N→∃ u models,MaskedPrefixInvariant M D rest S active target p (fresh p) v u models:=by
    intro p
    induction p with
    | zero =>
      intro _
      rw [h0]
      exact ⟨_,_,maskedPrefix_zero M D rest S active target v⟩
    | succ p ih =>
      intro hp
      obtain ⟨u,models,hh⟩:=ih (by omega)
      exact hsteps p (by omega) u models hh
  exact hgo N le_rfl

/-- Exact scalar and masked row norm -> strict original residual radius,
independent of the graph size or certificate representation. -/
theorem masked_strict_row {M:Finset (Fin n×Fin n)}
    {D:DyadicJet (Fin n) (Fin K)} {rest S rnum rden:ℤ}
    {m: TaylorModel (Fin n) (Fin K)} (hS:0<S) (hr:0<rden)
    (hm:MaskedSound M D rest S m)
    (v:Fin n→ℝ) (u:Fin K→ℝ) (hv:∀ j,|v j|≤1) (hu:∀ j,|u j|≤1)
    (hbound:maskedTotalBound M D rest*rden<S*rnum):
    |m.eval v u|<(rnum:ℝ)/rden:=by
  refine (masked_eval_bound hS hm v u hv hu).trans_lt ?_
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hd:0<(rden:ℝ):=by exact_mod_cast hr
  have h':(maskedTotalBound M D rest:ℝ)*(rden:ℝ)<(S:ℝ)*(rnum:ℝ):=by exact_mod_cast hbound
  exact (div_lt_div_iff₀ hs hd).mpr (by simpa [mul_comm] using h')

#print axioms maskedPrefix_run
#print axioms masked_strict_row
end
end ChapterSixVolume
