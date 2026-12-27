import FirstPoleOffAxis
import FirstPoleAngles
import FirstPoleProjection
import FirstPoleUnits

/-! Use the free pair of linear columns in the visible finite chart.
The case of two vanishing upper coefficients does not require division
by either coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3350000
set_option maxRecDepth 25000

variable {K : Type} [Field K] {V : ValuationSubring K}
  [CharZero (ResidueField V)] {τ : K} {D : IntermediateField ℚ (ResidueField V)}

theorem tracked_free_lower {T B W L : K[X]} (hτ : τ≠0) (hs : V.valuation τ<1)
    (hT : T=L+B*W) (z0 : T.coeff 0=0) (z4 : T.coeff 4=0)
    (hl : L.natDegree≤6) (hg : (parityGrade V.valuation (V.valuation τ)).Good L)
    (hb : tracked V τ D B) (hw : tracked V τ D W)
    (he : ∀ i, i=1 ∨ i=2 ∨ i=3 ∨ i=5 ∨ i=6 → view V τ L i ∈ D) :
    tracked V τ D L := by
  have determined (j : ℕ) (h : T.coeff j=0) : view V τ L j ∈ D := by
    have hw' := tracked.mul hτ hs hb hw
    rw [hT,coeff_add] at h
    have eq := layer_add hτ (hg j) (hw'.1 j)
    rw [h,layer_zero] at eq
    rw [view,eq_neg_of_add_eq_zero_left eq.symm]
    exact D.neg_mem (hw'.2 _)
  apply tracked_degree hl hg
  intro i hi
  rcases (show (i=1 ∨ i=2 ∨ i=3 ∨ i=5 ∨ i=6) ∨ i=0 ∨ i=4 by omega) with h|rfl|rfl
  · exact he _ h
  · exact determined _ z0
  · exact determined _ z4

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem high_visible_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hx : 1 < A.valuation (origInput x.val).x)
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
  have hn : τ≠0 := parameter_ne K
  obtain ⟨h,j⟩ := high_at_pole hc x ht hx hn hd
  obtain ⟨a,b,c,d⟩ := pole_three_scalars (f V) (f W) (f L) (f P) h j
    (rank_at_pole hc x ht h4 hx hn hd hr)
  let z : Fin 30 → ResidueField A :=
    ![f V 0,f V 1,f V 2,a,f V 4,b,c,f W 0,f W 1,f W 2,f L 1,f L 2,
      f P 0,f P 1,f P 2,f P 3,f P 4,f P 5,f P 6,f P 7,f P 8,
      red A w.t,red A w.c,red A w.s,layer A τ 1 w.r,
      f Z 0,f Z 1,f Z 2,f Z 4,f Z 8]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  obtain ⟨v3,v5,v6,l3,l5,l6,p11⟩ := d D (all 8) (all 9) (all 3) (all 5) (all 6)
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
    · exact v3
    · exact all 4
    · exact v5
    · exact v6
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) (w_top hy ok.cent) (by decide) (stretch_grade hd w0) ?_
    intro j hj
    interval_cases j
    · exact all 7
    · exact all 8
    · exact all 9
  have tl : tracked A τ D L := by
    refine tracked_free_lower hn hc.small hT ok.z0 ok.z4 hl (stretch_grade hd l0) tv tw ?_
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact all 10
    · exact all 11
    · exact l3
    · exact l5
    · exact l6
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
      · exact all 19
      · exact all 20
    exact p11
  obtain ⟨s,r⟩ := low_displacement_integral hc x ht h4
  have even {i : ℕ} {a : K} (hi : i%2=0) (h : A.valuation a≤1)
      (m : red A a∈D) : known A τ D i a :=
    ⟨⟨h,fun j => False.elim (by omega)⟩,by rw [layer_even _ _ hi];exact m⟩
  apply too_few hc x z (by decide)
  refine read_closed hc x (D:=D) tv tw tl tp
    (even (by decide) h4 (all 21)) (even (by decide) hc0 (all 22))
    (even (by decide) s (all 23)) ⟨⟨r,fun _ => hr⟩,all 24⟩ ?_
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact all 25
  · exact all 26
  · exact all 27
  · exact all 28
  · exact all 29

#print axioms tracked_free_lower
#print axioms high_visible_impossible
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
