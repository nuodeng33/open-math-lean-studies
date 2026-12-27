import FirstPoleUnits
import FirstPoleFinite
import FirstPoleProjection

/-! Visible odd direction, integral constant displacement and bounded x.
A pole in u gives at most 30 parameters for all 31 target labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem vertical_limits (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hx : A.valuation (origInput x.val).x≤1) (hu : 1 < A.valuation (origInput x.val).u)
    (hd : oddScale A.valuation x≤A.valuation (parameter K))
    (hr : A.valuation (origInput x.val).r≤A.valuation (parameter K)) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let L := lOf Y T
    let P := pOf Y T
    let τ := parameter K
    A.valuation (L.coeff 3-P.coeff 11)<A.valuation τ ∧
    A.valuation (L.coeff 5)<A.valuation τ ∧ A.valuation (L.coeff 6)<1 := by
  have pos := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr (parameter_ne K))
  have t := vertical_cut hc x ht h4 hx hu (parameter_ne K) hd hr
  have a := t 3 (by decide)
  have b := t 5 (by decide)
  have c := t 6 (by decide)
  dsimp only at a b c
  rw [ite_eq_left rfl,show (3:ℕ)%2=1 from rfl,pow_one,map_div₀,div_lt_one₀ pos] at a
  rw [ite_eq_right (by decide),sub_zero,show (5:ℕ)%2=1 from rfl,pow_one,map_div₀,div_lt_one₀ pos] at b
  rw [ite_eq_right (by decide),sub_zero,show (6:ℕ)%2=0 from rfl,pow_zero,div_one] at c
  exact ⟨a,b,c⟩

theorem vertical_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hx : A.valuation (origInput x.val).x≤1) (hu : 1 < A.valuation (origInput x.val).u)
    (hc0 : A.valuation (origInput x.val).c≤1)
    (hd : oddScale A.valuation x≤A.valuation (parameter K))
    (hr : A.valuation (origInput x.val).r≤A.valuation (parameter K)) : False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  let Z := Y%ₘAffineB.twelfth x.val
  let f := view A τ
  let z : Fin 30 → ResidueField A :=
    ![f V 0,f V 1,f V 2,f V 3,f V 4,f V 5,f V 6,f W 0,f W 1,f W 2,f L 1,f L 2,
      f P 0,f P 1,f P 2,f P 3,f P 4,f P 5,f P 6,f P 8,
      red A w.t,red A w.c,red A w.s,layer A τ 1 w.r,red A w.x,
      f Z 0,f Z 1,f Z 2,f Z 4,f Z 8]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  obtain ⟨_,_,v0,p0,w0,l0,_⟩ := scaled_divisions hc x ht
  have tv : tracked A τ D V := by
    refine tracked_centered (n:=6) (v_top hy ok.cent) (by decide) (stretch_grade hd v0) ?_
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
    refine tracked_centered (n:=2) (w_top hy ok.cent) (by decide) (stretch_grade hd w0) ?_
    intro j hj
    interval_cases j
    · exact all 7
    · exact all 8
    · exact all 9
  have ka : known A τ D 0 w.x := by
    refine ⟨⟨hx,fun j => False.elim (by omega)⟩,?_⟩
    rw [layer_even _ _ (by decide)]
    exact all 24
  have ke := top_label hc x ka tv tw
  obtain ⟨h3,h5,h6⟩ := vertical_limits hc x ht h4 hx hu hd hr
  have tl : tracked A τ D L := by
    refine tracked_lower (P:=P) hn hc.small hT ok.z0 ok.z4 hl (stretch_grade hd l0)
      tv tw ke ?_ h3 h5 h6
    intro j hj
    rcases hj with rfl|rfl
    · exact all 10
    · exact all 11
  have tp : tracked A τ D P := by
    have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
      change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
      rw [ok.P9,ok.P11,mul_assoc]
    refine tracked_p hn hc.small (Nat.le_of_lt_succ (p_bound ok.cent))
      (stretch_grade hd p0) tv ok.P10 h9 ?_
    intro j hj
    rcases hj with le|rfl
    · interval_cases j
      · exact all 12
      · exact all 13
      · exact all 14
      · exact all 15
      · exact all 16
      · exact all 17
      · exact all 18
      · exact (seventh_label hc x ka tv tw tl).2
      · exact all 19
    exact ke.2
  obtain ⟨s,r⟩ := low_displacement_integral hc x ht h4
  have even {i : ℕ} {a : K} (hi : i%2=0) (h : A.valuation a≤1)
      (m : red A a∈D) : known A τ D i a :=
    ⟨⟨h,fun j => False.elim (by omega)⟩,by rw [layer_even _ _ hi];exact m⟩
  apply too_few hc x z (by decide)
  refine read_closed hc x (D:=D) tv tw tl tp
    (even (by decide) h4 (all 20)) (even (by decide) hc0 (all 21))
    (even (by decide) s (all 22)) ⟨⟨r,fun _ => hr⟩,all 23⟩ ?_
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact all 25
  · exact all 26
  · exact all 27
  · exact all 28
  · exact all 29

#print axioms vertical_limits
#print axioms vertical_impossible
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
