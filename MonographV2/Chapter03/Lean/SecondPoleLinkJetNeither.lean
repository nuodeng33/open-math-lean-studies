import SecondPoleLinkJetSwap
import SecondFiniteConstantNeitherZeroA

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {E : Type} [Field E] [Algebra ℚ E]

def sparseSlots : ℕ→ℕ→ℕ→List (ℕ×ℕ)
  | 0,_,_ => []
  | n+1,i,k =>
    let tail := sparseSlots n (i+1) (k/64)
    if k%64=0 then tail else (i,k%64)::tail

def sparseValue (z : ℕ→E) : List (ℕ×ℕ)→E
  | [] => 1
  | (i,e)::t => z i^e*sparseValue z t

omit [Algebra ℚ E] in
theorem sparse_key_eq (z : ℕ→E) : ∀ n i m,
    evalMKey z n i m=sparseValue z (sparseSlots n i m)
  | 0,_,_ => rfl
  | n+1,i,m => by
    rw [evalMKey,sparse_key_eq z n (i+1) (m/64),sparseSlots]
    by_cases h : m%64=0
    · simp [h]
    simp only [h,ite_false,sparseValue]

def jetSparse (r : RP) := r.map (fun a => (sparseSlots 41 0 a.1,a.2))

def jetSparseValue (z : ℕ→E) : List (List (ℕ×ℕ)×ℚ)→E
  | [] => 0
  | (u,c)::r => algebraMap ℚ E c*sparseValue z u+jetSparseValue z r

theorem jet_sparse_eq (z : ℕ→E) :
    ∀ r : RP, evalR 41 z r=jetSparseValue z (jetSparse r)
  | [] => rfl
  | (k,c)::r => by
    rw [evalR,sparse_key_eq,jet_sparse_eq z r]
    rfl

theorem jet_sparse_cut (z : ℕ→E) (ha : z 0=0) (r : RP)
    (h : evalR 41 (secondChartMask false false z) r=0) :
    jetSparseValue z (jetSparse (jetDrop 0 (secondChartProject false false 41 r)))=0 := by
  rw [←jet_sparse_eq]
  have he := jet_drop_mul z z 1 0 (by decide) (secondChartProject false false 41 r)
    (by rw [ha,mul_zero]) (fun _ _ => rfl)
  rwa [one_mul,one_mul,secondChartProject_eval,h,eq_comm] at he

theorem jet_zero_a [CharZero E] (z : ℕ→E) (hAI : AlgebraicIndependent ℚ (biScalarLabels z))
    (ha : z 0=0) (hf : z 2=1) (hp : JetPriority (z 1) (z 3))
    (h : ConstantHeads (secondChartMask false false z)) : False := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  have e0 := jet_sparse_cut z ha _ h0
  have e1 := jet_sparse_cut z ha _ h1
  have e2 := jet_sparse_cut z ha _ h2
  have e3 := jet_sparse_cut z ha _ h3
  rw [show jetSparse (jetDrop 0 (secondChartProject false false 41 chartPacked004Value0))=
    [([(2,1),(3,1)],(2:ℚ)/3)] by decide +kernel] at e0
  rw [show jetSparse (jetDrop 0 (secondChartProject false false 41 chartPacked044Value677))=
    [([(2,1),(5,1)],(2:ℚ)),([(2,1),(13,2)],(2:ℚ)/3),([(2,1),(17,1)],(-2:ℚ)/3),
     ([(2,1),(13,1),(24,1)],(-2:ℚ)),([(2,1),(24,2)],(2:ℚ))] by decide +kernel] at e1
  rw [show jetSparse (jetDrop 0 (secondChartProject false false 41 chartPacked044Value678))=
    [([(3,1),(5,1)],(2:ℚ)),([(3,1),(13,2)],(2:ℚ)/3),([(1,1),(13,3)],(2:ℚ)),
     ([(3,1),(17,1)],(-2:ℚ)/3),([(3,1),(13,1),(24,1)],(-2:ℚ)),
     ([(1,1),(13,2),(24,1)],(-16:ℚ)),([(1,1),(17,1),(24,1)],(-2:ℚ)),
     ([(3,1),(24,2)],(2:ℚ)),([(1,1),(13,1),(24,2)],(45:ℚ)),
     ([(1,1),(24,3)],(-40:ℚ)),([(1,1),(40,1)],(1:ℚ))] by decide +kernel] at e2
  rw [show jetSparse (jetDrop 0 (secondChartProject false false 41 chartPacked044Value679))=
    [([(1,1),(2,1),(5,1)],(6:ℚ)),([(2,1),(3,1),(13,1)],(-2:ℚ)/3),
     ([(1,1),(2,1),(13,2)],(-10:ℚ)/3),([(1,1),(2,1),(17,1)],(-8:ℚ)/3),
     ([(2,1),(3,1),(24,1)],(2:ℚ)),([(1,1),(2,1),(13,1),(24,1)],(24:ℚ)),
     ([(1,1),(2,1),(24,2)],(-34:ℚ))] by decide +kernel] at e3
  have a : (2/3:E)*z 3=0 := by
    simpa [jetSparseValue,sparseValue,hf,map_div₀] using e0
  have hb : z 1=1 := by
    rcases hp with h|⟨_,hg⟩
    · exact h
    rw [hg] at a
    norm_num at a
  norm_num [jetSparseValue,sparseValue,hf,hb,map_div₀] at e1 e2 e3
  have s28 : biScalarLabels z 28=z 13 := by norm_num [biScalarLabels]
  have s24 : biScalarLabels z 24=z 17 := by norm_num [biScalarLabels]
  have s20 : biScalarLabels z 20=z 40 := by norm_num [biScalarLabels]
  apply second_constant_neither_zero_a_obstruction (biScalarLabels z) hAI (z 24) (z 5) (z 3) a
  · rw [s28,s24]
    linear_combination e1
  · rw [s28,s24,s20]
    linear_combination e2
  rw [s28,s24]
  linear_combination e3

theorem jet_neither [CharZero E] (z : ℕ→E) (hAI : AlgebraicIndependent ℚ (biScalarLabels z))
    (ha : JetPriority (z 0) (z 2)) (hb : JetPriority (z 1) (z 3))
    (hz : JetFourth (secondChartMask false false z) ∨ JetThird (secondChartMask false false z)) :
    False := by
  have hh : ConstantHeads (secondChartMask false false z) := hz.elim And.left And.left
  by_cases a : z 0=0
  · exact jet_zero_a z hAI a (ha.resolve_left (by rw [a];exact zero_ne_one)).2 hb hh
  by_cases b : z 1=0
  · exact jet_zero_a (secondFiniteSwap z) (secondFiniteSwap_independent z hAI) b
      (hb.resolve_left (by rw [b];exact zero_ne_one)).2 ha (jet_mask_heads_swap false false z hh)
  have h0 : z 0=1 := ha.resolve_right (fun q => a q.1)
  have h1 : z 1=1 := hb.resolve_right (fun q => b q.1)
  rcases hz with h|h
  · exact jet_rank24 z h0 h1 hAI h
  have hH := h.2.1
  rw [←secondChartProject_eval,
    show secondChartProject false false 41 biProjectedRow2=
      secondChartProject false true 41 biProjectedRow2 by decide +kernel,
    secondChartProject_eval,secondFiniteLost_H_one,h0,h1] at hH
  norm_num at hH

#print axioms sparseSlots
#print axioms sparseValue
#print axioms sparse_key_eq
#print axioms jetSparse
#print axioms jetSparseValue
#print axioms jet_sparse_eq
#print axioms jet_sparse_cut
#print axioms jet_zero_a
#print axioms jet_neither
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
