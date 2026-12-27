import FirstPoleHighLabels

/-! In the wide quadratic region the seven vanishing or dependent coordinates leave thirty generators. This contradicts independence of the full target. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem seven_restrictions (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (eq : oddScale A.valuation x=A.valuation (parameter K)) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let f := view A (parameter K)
    f W 1=0 → f L 6=0 → f L 5=0 → f L 3=0 → f P 11=0 → f P 7=0 →
    f P 5=f P 8*f V 5 → False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro w Y T V W L P f wl l6 l5 l3 p11 p7 p5
  let τ := parameter K
  let O := Y%ₘT
  let z : Fin 30 → ResidueField A :=
    ![f V 0,f V 1,f V 2,f V 3,f V 4,f V 5,f V 6,f W 0,f W 2,f L 1,f L 2,
      f P 0,f P 1,f P 2,f P 3,f P 4,f P 6,f P 8,
      f O 0,f O 1,f O 2,f O 3,f O 4,f O 5,f O 6,f O 7,f O 8,f O 9,f O 10,f O 11]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have sc := scaled_divisions hc x ht
  rw [eq] at sc
  obtain ⟨_,_,v0,p0,w0,l0,r0⟩ := sc
  have tv : tracked A τ D V := by
    refine tracked_centered (n:=6) (v_top hy ok.cent) (by decide) v0 ?_
    intro j hj
    interval_cases j
    · exact all 0
    · exact all 1
    · exact all 2
    · exact all 3
    · exact all 4
    · exact all 5
    · exact all 6
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) (w_top hy ok.cent) (by decide) w0 ?_
    intro j hj
    interval_cases j
    · exact all 7
    · change f W 1∈D;rw [wl];exact D.zero_mem
    · exact all 8
  have tl : tracked A τ D L := by
    refine tracked_free_lower hn hc.small hT ok.z0 ok.z4 hl l0 tv tw ?_
    intro j hj
    change f L j∈D
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact all 9
    · exact all 10
    · rw [l3];exact D.zero_mem
    · rw [l5];exact D.zero_mem
    rw [l6];exact D.zero_mem
  have tp : tracked A τ D P := by
    have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
      change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
      rw [ok.P9,ok.P11,mul_assoc]
    refine tracked_p hn hc.small (Nat.le_of_lt_succ (p_bound ok.cent)) p0 tv ok.P10 h9 ?_
    intro j hj
    change f P j∈D
    rcases hj with hg|rfl
    · interval_cases j
      · exact all 11
      · exact all 12
      · exact all 13
      · exact all 14
      · exact all 15
      · rw [p5];exact D.mul_mem (all 17) (all 5)
      · exact all 16
      · rw [p7];exact D.zero_mem
      · exact all 17
    rw [p11];exact D.zero_mem
  have tr : tracked A τ D O := by
    have bo : O.natDegree≤11 := Nat.le_of_lt_succ (rem_bound ok.cent.monic ok.cent.degree (by decide))
    refine tracked_degree bo r0 ?_
    intro j hj
    interval_cases j
    · exact all 18
    · exact all 19
    · exact all 20
    · exact all 21
    · exact all 22
    · exact all 23
    · exact all 24
    · exact all 25
    · exact all 26
    · exact all 27
    · exact all 28
    · exact all 29
  apply too_few hc x z (by decide)
  exact tracked.eval_rows hn hc.small hT (v_decompose Y T) tv tw tl tp tr

#print axioms seven_restrictions
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
