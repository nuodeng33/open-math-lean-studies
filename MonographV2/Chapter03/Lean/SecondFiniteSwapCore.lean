import SecondFiniteChartResidualDigits

namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1000000

/-- The same exact coefficient and exponent pair in a computable form. -/
def secondResidualTerms {k:ℕ} (idx:ℕ→Fin k) (n:ℕ) (p:RP):List (List ℕ×ℚ):=
  p.map (fun r=>(secondKeyDigits idx n 0 r.1,r.2))

theorem secondKeyDigits_cross_eq {k:ℕ} (idx idx':ℕ→Fin k) (n i m t:ℕ)
    (h:secondKeyDigits idx n i m=secondKeyDigits idx' n i t):
    secondKeyExponent idx n i m=secondKeyExponent idx' n i t:=by
  have H:=List.ofFn_injective h
  ext j
  rw [secondKeyExponent_apply,secondKeyExponent_apply]
  exact congrFun H j

theorem secondResidualTerms_poly {k:ℕ} (idx idx':ℕ→Fin k) (n:ℕ):∀ p q:RP,
    secondResidualTerms idx n p=secondResidualTerms idx' n q →
      secondResidualPoly idx n p=secondResidualPoly idx' n q
  | [],[],_=>rfl
  | [],(m,c)::q,h=>by simp [secondResidualTerms] at h
  | (m,c)::p,[],h=>by simp [secondResidualTerms] at h
  | (m,c)::p,(t,d)::q,h=>by
    have hh:(secondKeyDigits idx n 0 m,c)=(secondKeyDigits idx' n 0 t,d) ∧
      secondResidualTerms idx n p=secondResidualTerms idx' n q:=List.cons.inj h
    have he:=secondKeyDigits_cross_eq idx idx' n 0 m t (congrArg Prod.fst hh.1)
    have hc:c=d:=congrArg Prod.snd hh.1
    rw [secondResidualPoly,secondResidualPoly,he,hc,secondResidualTerms_poly idx idx' n p q hh.2]

theorem secondEvalR_perm (n:ℕ) (x:ℕ→E) {p q:RP} (h:p.Perm q):evalR n x p=evalR n x q:=by
  induction h with
  | nil=>rfl
  | cons a h ih=>rcases a with ⟨m,c⟩;simp only [evalR,ih]
  | swap a b l=>rcases a with ⟨m,c⟩;rcases b with ⟨t,d⟩;simp only [evalR];ring
  | trans h₁ h₂ ih₁ ih₂=>exact ih₁.trans ih₂

theorem secondEvalR_reindexed {k:ℕ} (idx idx':ℕ→Fin k) (z:Fin k→E) (n:ℕ) (p p' q:RP)
    (hp:p.Perm p') (h:secondResidualTerms idx n p'=secondResidualTerms idx' n q):
    evalR n (z∘idx) p=evalR n (z∘idx') q:=by
  rw [secondEvalR_perm n (z∘idx) hp,←secondResidual_eval idx z n p',←secondResidual_eval idx' z n q]
  rw [secondResidualTerms_poly idx idx' n p' q h]

#print axioms secondResidualTerms_poly
#print axioms secondEvalR_reindexed
end
end MultiplicationBudget.BReflection.QuarterRank
