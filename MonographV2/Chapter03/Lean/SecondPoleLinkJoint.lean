import SecondPoleLinkVert
import SecondPoleLinkOpenRows

/-! Closing the double-lost finite base using the two actual direction
kernels, their mixed response, and the eight literal base labels. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank Set
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

omit [CharZero E] in
theorem base_rank_eight (z : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut z))
    (s : Set E) (hk : ∀ i : Fin 31, i.val < 13 → z i ∈ IntermediateField.adjoin ℚ s) :
    (8:ℕ∞) ≤ trRank s := by
  let K := IntermediateField.adjoin ℚ s
  have ho (j : Fin 8) : baseOut z j ∈ K := even_column_mem K z hk j
  exact readout_rank hy ho

omit [CharZero E] in
theorem open_rank_eight (z : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut z))
    (F G j : E) (hs : solved z F G)
    (ht : (j=z 2 ∧ G = -(F^2)) ∨
      (j=G ∧ z 2=planeT (z 5) (z 1) (z 4) (z 3) F (z 0) G/2)) :
    (8:ℕ∞) ≤ trRank (insert (z 0) (range (![z 5,z 1,z 4,z 3,F,j,z 11,z 12] : Fin 8 → E))) := by
  let q : Fin 8 → E := ![z 5,z 1,z 4,z 3,F,j,z 11,z 12]
  let K := IntermediateField.adjoin ℚ (insert (z 0) (range q))
  have h0 : z 0 ∈ K := IntermediateField.subset_adjoin _ _ (mem_insert _ _)
  have h (i : Fin 8) : q i ∈ K :=
    IntermediateField.subset_adjoin _ _ (mem_insert_of_mem _ ⟨i,rfl⟩)
  have h5 : z 5 ∈ K := h 0
  have h1 : z 1 ∈ K := h 1
  have h4 : z 4 ∈ K := h 2
  have h3 : z 3 ∈ K := h 3
  have hF : F ∈ K := h 4
  have hj : j ∈ K := h 5
  have h11 : z 11 ∈ K := h 6
  have h12 : z 12 ∈ K := h 7
  have htg : z 2 ∈ K ∧ G ∈ K := by
    rcases ht with ⟨rfl,hG⟩|⟨rfl,hT⟩
    · rw [hG]
      exact ⟨hj,K.neg_mem (pow_mem hF 2)⟩
    rw [hT]
    exact ⟨K.div_mem (planeT_mem K h5 h1 h4 h3 hF h0 hj) (K.natCast_mem 2),hj⟩
  obtain ⟨h2,hG⟩ := htg
  obtain ⟨hu,hv,hb,hd,hg⟩ := hs
  have h7 : z 7 ∈ K := by rw [hu];exact solveU_mem K h5 h1 h4 h3 hF h0
  have h6 : z 6 ∈ K := by rw [hv];exact solveV_mem K h5 h1 h4 h3 hF h0 h2 hG
  have h9 : z 9 ∈ K := by rw [hb];exact solveB_mem K h5 h1 h4 h3 hF h0 h2 hG
  have h8 : z 8 ∈ K := by rw [hd];exact solveD_mem K h5 h1 h4 h3 hF h0 h2 hG
  have h10 : z 10 ∈ K := by
    rw [hg]
    exact K.div_mem (solveG_mem K h5 h1 h4 h3 hF h0 h2 hG) (K.natCast_mem 2)
  apply base_rank_eight z hy
  exact baseSlots (fun i => z i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- In the original residue field the common direction kernel cannot carry
two nonzero columns with all mixed coefficients zero over an independent base. -/
theorem no_joint (z : QuarterRank.Source E) : ¬ jointRows z := by
  intro hj
  have hd := joint_open_plane z hj
  have hy : AlgebraicIndependent ℚ (baseOut z) := by rw [baseOut_original];exact hj.1
  have hz := hj.2.1
  have hx := hj.2.2.1
  let D := z 16*z 23-z 15*z 24
  have hD : D ≠ 0 := sub_ne_zero.mpr hd
  let F := (z 17*z 23-z 15*z 25)/D
  let G := (z 16*z 25-z 17*z 24)/D
  have hf : z 25=F*z 24+G*z 23 := by
    unfold F G
    field_simp
    unfold D
    ring
  have ho : z 17=F*z 16+G*z 15 := by
    unfold F G
    field_simp
    unfold D
    ring
  obtain ⟨hs,hcase⟩ := solve_axes z hz hx F G hf ho hd
  have H := open_response z hz hx F G hf ho hs hd
  rcases hcase with h|h
  · have h8 := open_rank_eight z hy F G (z 2) hs (Or.inl ⟨rfl,h⟩)
    rw [h] at H
    exact (lost_rank (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) (z 11) (z 12) H).not_ge h8
  have h8 := open_rank_eight z hy F G G hs (Or.inr ⟨rfl,h⟩)
  rw [h] at H
  exact (cross_rank (z 5) (z 1) (z 4) (z 3) F (z 0) G (z 11) (z 12) H).not_ge h8

#print axioms base_rank_eight
#print axioms open_rank_eight
#print axioms no_joint
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
