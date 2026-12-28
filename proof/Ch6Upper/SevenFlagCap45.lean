module
public import Ch6Upper.SevenFlagPhysical45

@[expose] public section
namespace MF25.SevenFlag
open Polynomial

private theorem flagPolyLin_deg (a : List ℝ) (ps : List ℝ[X]) (d : ℕ)
    (h : ∀ p∈ps,p.natDegree≤d) : (flagPolyLin a ps).natDegree≤d := by
  induction a generalizing ps with
  | nil => simp [flagPolyLin]
  | cons x xs ih =>
    cases ps with
    | nil => simp [flagPolyLin]
    | cons p qs =>
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le x p).trans (h p (by simp)))
        (ih qs (fun q hq=>h q (by simp [hq])))

/-- The original subtraction of the two degree-24 products cancels
all terms above degree twenty. Thus the literal output is never truncated. -/
theorem flagDPhys_degree_le (w : Fin 45 → ℝ) : (flagDPhys w).natDegree ≤ 20 := by
  have hQ : (flagQPhys w).natDegree≤4 := by unfold flagQPhys; compute_degree!
  have hR : (flagRPhys w).natDegree≤8 := by unfold flagRPhys; compute_degree!
  have h2 : ∀ p∈([X,X^2]:List ℝ[X]),p.natDegree≤4 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> simp
  have h3 : ∀ p∈([X,X^2,flagQPhys w]:List ℝ[X]),p.natDegree≤8 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · simp
    · simp
    · exact hQ.trans (by decide)
  have hT : ∀ p∈flagTPhys w,p.natDegree≤8 := by
    intro p hp; simp only [flagTPhys,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact hQ.trans (by decide)
    · exact hR
  have hH : (flagHPhys w).natDegree≤12 := by
    unfold flagHPhys
    exact natDegree_mul_le_of_le
      (natDegree_add_le_of_degree_le hR (flagPolyLin_deg _ _ 8 h3))
      (natDegree_add_le_of_degree_le hQ (flagPolyLin_deg _ _ 4 h2))
  let U1 := flagPolyLin [w 9,w 10,w 11,w 12] (flagTPhys w)
  let V1 := flagPolyLin [w 13,w 14,w 15,w 16] (flagTPhys w)
  let U2 := flagPolyLin [w 17,w 18,w 19,w 20] (flagTPhys w)
  let V2 := flagPolyLin [w 21,w 22,w 23,w 24] (flagTPhys w)
  have hU1 : U1.natDegree≤8 := flagPolyLin_deg _ _ 8 hT
  have hV1 : V1.natDegree≤8 := flagPolyLin_deg _ _ 8 hT
  have hU2 : U2.natDegree≤8 := flagPolyLin_deg _ _ 8 hT
  have hV2 : V2.natDegree≤8 := flagPolyLin_deg _ _ 8 hT
  have he : flagDPhys w = flagHPhys w*(U2+V2-(U1+V1))+(U2*V2-U1*V1) := by
    unfold flagDPhys flagB1Phys flagB2Phys U1 U2 V1 V2
    ring
  rw [he]
  have hlin : (U2+V2-(U1+V1)).natDegree≤8 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le hU2 hV2) (natDegree_add_le_of_degree_le hU1 hV1))
  have hmul : (flagHPhys w*(U2+V2-(U1+V1))).natDegree≤20 := natDegree_mul_le_of_le hH hlin
  have hdiff : (U2*V2-U1*V1).natDegree≤16 := (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le hU2 hV2) (natDegree_mul_le_of_le hU1 hV1))
  exact natDegree_add_le_of_degree_le hmul (hdiff.trans (by decide))

theorem flagYPhys_degree_le (w : Fin 45 → ℝ) : (flagYPhys w).natDegree ≤ 44 := by
  have hQ : (flagQPhys w).natDegree≤4 := by unfold flagQPhys; compute_degree!
  have hR : (flagRPhys w).natDegree≤8 := by unfold flagRPhys; compute_degree!
  have h2 : ∀ p∈([X,X^2]:List ℝ[X]),p.natDegree≤4 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> simp
  have h3 : ∀ p∈([X,X^2,flagQPhys w]:List ℝ[X]),p.natDegree≤8 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · simp
    · simp
    · exact hQ.trans (by decide)
  have hT : ∀ p∈flagTPhys w,p.natDegree≤8 := by
    intro p hp; simp only [flagTPhys,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact hQ.trans (by decide)
    · exact hR
  have hH : (flagHPhys w).natDegree≤12 := by
    unfold flagHPhys
    exact natDegree_mul_le_of_le
      (natDegree_add_le_of_degree_le hR (flagPolyLin_deg _ _ 8 h3))
      (natDegree_add_le_of_degree_le hQ (flagPolyLin_deg _ _ 4 h2))
  have hW : ∀ p∈flagWPhys w,p.natDegree≤12 := by
    intro p hp; simp only [flagWPhys,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · simp
    · simp
    · exact hQ.trans (by decide)
    · exact hR.trans (by decide)
    · exact hH
  have hB1 : (flagB1Phys w).natDegree≤24 := by
    unfold flagB1Phys
    exact natDegree_mul_le_of_le
      (natDegree_add_le_of_degree_le hH ((flagPolyLin_deg _ _ 8 hT).trans (by decide)))
      (natDegree_add_le_of_degree_le hH ((flagPolyLin_deg _ _ 8 hT).trans (by decide)))
  have hD := flagDPhys_degree_le w
  have hF : (flagFPhys w).natDegree≤24 := by
    unfold flagFPhys
    apply natDegree_add_le_of_degree_le
    · exact natDegree_add_le_of_degree_le hB1 ((natDegree_C_mul_le _ _).trans (hD.trans (by decide)))
    · exact (flagPolyLin_deg _ _ 12 hW).trans (by decide)
  have hG : (flagGPhys w).natDegree≤20 := by
    unfold flagGPhys
    exact natDegree_add_le_of_degree_le hD ((flagPolyLin_deg _ _ 12 hW).trans (by decide))
  unfold flagYPhys
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le hF hG)
  · exact (flagPolyLin_deg _ _ 12 hW).trans (by decide)

#print axioms flagDPhys_degree_le
#print axioms flagYPhys_degree_le
end MF25.SevenFlag
