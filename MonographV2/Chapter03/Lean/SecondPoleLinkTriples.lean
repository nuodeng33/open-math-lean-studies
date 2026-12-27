import SecondPoleLinkLabelField

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

/-- The surviving direction has a nonzero top entry. After normalization,
the mixed residual forces u=0 or n=c. Each choice leaves seven base entries. -/
theorem pure_one (w : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut w))
    (hw : ZeroRows w) (hm : w 23 = 1) (ha : w 5 = 0)
    (hv : w 6 = threeSol6 w) (hb : w 9 = threeSol9 w)
    (hU : w 26 = 3*w 7) (hr : (w 1 - w 24)*w 7 = 0) : False := by
  classical
  let p : Fin 7 → E := ![w 0,w 1,w 3,w 4,if w 7=0 then w 24 else w 7,w 11,w 12]
  let K := IntermediateField.adjoin ℚ (range p)
  have h0 : w 0 ∈ K := known p 0
  have h1 : w 1 ∈ K := known p 1
  have h3 : w 3 ∈ K := known p 2
  have h4 : w 4 ∈ K := known p 3
  have h5 : w 5 ∈ K := ha.symm ▸ K.zero_mem
  have h11 : w 11 ∈ K := known p 5
  have h12 : w 12 ∈ K := known p 6
  have hp : (if w 7=0 then w 24 else w 7) ∈ K := known p 4
  have hboth : w 7 ∈ K ∧ w 24 ∈ K := by
    by_cases h : w 7=0
    · rw [ite_eq_left h] at hp
      exact ⟨h.symm ▸ K.zero_mem,hp⟩
    rw [ite_eq_right h] at hp
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right h)
    exact ⟨hp,he ▸ h1⟩
  obtain ⟨h7,h24⟩ := hboth
  have ht : w 2 = -(w 0)*w 1+w 0*w 24-(w 1)^2*w 24+(w 1)^2*w 4+
      w 1*w 24*w 4-w 1*(w 4)^2-w 24*w 3+w 3*w 4 := by
    have h := oneSol6_eq w hw hm
    unfold oneSol6 at h
    rw [ha] at h
    unfold threeSol6 at hv
    linear_combination (h-hv+hr)/2
  have ho : w 25 = -w 0+w 1*w 4-w 1*w 24+w 3-(w 4)^2+w 24*w 4-w 7 := by
    have h := head_eq26 w hw
    unfold head26 at h
    rw [hm,ha] at h
    linear_combination (h-hU)/2
  have h2 : w 2 ∈ K := by
    rw [ht]
    exact (K.add_mem (K.sub_mem (K.sub_mem (K.add_mem (K.add_mem (K.sub_mem (K.add_mem (K.mul_mem (K.neg_mem h0) h1) (K.mul_mem h0 h24)) (K.mul_mem (pow_mem h1 2) h24)) (K.mul_mem (pow_mem h1 2) h4)) (K.mul_mem (K.mul_mem h1 h24) h4)) (K.mul_mem h1 (pow_mem h4 2))) (K.mul_mem h24 h3)) (K.mul_mem h3 h4))
  have h25 : w 25 ∈ K := by
    rw [ho]
    exact (K.sub_mem (K.add_mem (K.sub_mem (K.add_mem (K.sub_mem (K.add_mem (K.neg_mem h0) (K.mul_mem h1 h4)) (K.mul_mem h1 h24)) h3) (pow_mem h4 2)) (K.mul_mem h24 h4)) h7)
  have h6 : w 6 ∈ K := by rw [hv]; exact threeSol6_mem K w h1 h4 h7
  have h9 : w 9 ∈ K := by rw [hb]; exact threeSol9_mem K w h0 h1 h3 h4 h7
  have h8 : w 8 ∈ K := by
    rw [oneSol8_eq w hw hm]
    exact oneSol8_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  have h10 : w 10 ∈ K := by
    rw [oneSol10_eq w hw hm]
    exact oneSol10_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  apply eight_impossible w hy p
  exact baseSlots (fun i => w i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- The top entry vanishes. The middle entry can be set to 1. Then the
mixed residual kills u and a pure direction equation recovers r. -/
theorem pure_two (w : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut w))
    (hw : ZeroRows w) (hm : w 23 = 0) (hn : w 24 = 1) (ha : w 5 = 0)
    (hv : w 6 = threeSol6 w) (hb : w 9 = threeSol9 w)
    (hU : w 26 = 0) (hr : w 7 = 0) : False := by
  let p : Fin 7 → E := ![w 0,w 1,w 2,w 4,w 10,w 11,w 12]
  let K := IntermediateField.adjoin ℚ (range p)
  have h0 : w 0 ∈ K := known p 0
  have h1 : w 1 ∈ K := known p 1
  have h2 : w 2 ∈ K := known p 2
  have h4 : w 4 ∈ K := known p 3
  have h5 : w 5 ∈ K := ha.symm ▸ K.zero_mem
  have h7 : w 7 ∈ K := hr.symm ▸ K.zero_mem
  have h10 : w 10 ∈ K := known p 4
  have h11 : w 11 ∈ K := known p 5
  have h12 : w 12 ∈ K := known p 6
  have ht : w 3 = w 0-(w 1)^2+w 1*w 4 := by
    have h := twoSol7_eq w hw hm hn
    unfold twoSol7 at h
    rw [ha,hr] at h
    linear_combination h/2
  have ho : w 25 = -w 1+w 4 := by
    have h := head_eq26 w hw
    unfold head26 at h
    rw [hm,hn,ha,hU] at h
    linear_combination h/2
  have h3 : w 3 ∈ K := by
    rw [ht]
    exact K.add_mem (K.sub_mem h0 (pow_mem h1 2)) (K.mul_mem h1 h4)
  have h25 : w 25 ∈ K := by rw [ho]; exact K.add_mem (K.neg_mem h1) h4
  have h6 : w 6 ∈ K := by rw [hv]; exact threeSol6_mem K w h1 h4 h7
  have h9 : w 9 ∈ K := by rw [hb]; exact threeSol9_mem K w h0 h1 h3 h4 h7
  have h8 : w 8 ∈ K := by
    rw [twoSol8_eq w hw hm hn]
    exact twoSol8_mem K w h0 h1 h2 h3 h4 h5 h6 h25
  apply eight_impossible w hy p
  exact baseSlots (fun i => w i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12


#print axioms pure_one
#print axioms pure_two
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
