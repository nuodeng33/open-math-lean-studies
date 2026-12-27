import SecondPoleLinkWeightedLabel
import SecondPoleLinkBackwardRest
import SecondPoleLinkDeepProportional

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


structure SecondFlatRows (q : SecondActualPrime) (A B : PencilSource) : Prop where
  f : secondV q secondOriginalEvenRow.f<secondV q A
  g : secondV q secondOriginalOddRow.g<secondV q B
  k : secondV q secondFiniteActualH0.snd<secondV q A*secondV q B
  j : secondV q secondFiniteActualH1.snd<secondV q A*secondV q B

#print axioms SecondFlatRows

theorem single_recover_end {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    (g g₀ : Grade R) {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (rat : ∀ c : ℚ, g.pure 0 (algebraMap ℚ R c))
    (high : Above g Y 24) (a : g.pure 2 w.a) (b : g.pure 1 w.b)
    (d : g.pure 0 w.d) (f : g.pure 2 w.f) (z : g.pure 1 w.g)
    (J : let T := sectionT Y w
         let W := wOf Y T
         g.pure 3 ((lOf Y T).coeff 3-W.coeff 1*w.f-W.coeff 2*w.g))
    (h₇ : let T := sectionT Y w
          let P := pOf Y T
          g.pure 3 (P.coeff 7-P.coeff 11*(vOf Y T).coeff 4))
    (hT₀ : g₀.Good (sectionT Y w)) (hP₀ : g₀.Good (pOf Y (sectionT Y w)))
    (he : g.pure 3 ((pOf Y (sectionT Y w)).coeff 11))
    (h19 : g.pure 3 (Y.coeff 19))
    (h6 : g.pure 2 (cut (vOf Y (sectionT Y w)) (pOf Y (sectionT Y w)) 6))
    (h5 : g.pure 1 (cut (vOf Y (sectionT Y w)) (pOf Y (sectionT Y w)) 5))
    (hsrc : LeadingCancel g g₀ Y (sectionT Y w)) :
    g.pure 2 (Y.coeff 22) ∧ g.pure 1 (Y.coeff 21) ∧
      g.pure 0 (Y.coeff 20) ∧ g.pure 2 (Y.coeff 18) ∧ g.pure 1 (Y.coeff 17) := by
  obtain ⟨hu,hD⟩ := recover_fourth g hy w rat high a b d f z J
  dsimp only at h₇
  have h7 := g.add h₇ (gen_mul g he (hD 4))
  rw [sub_add_cancel] at h7
  obtain ⟨hT',h22,h21⟩ := backward_section g g₀ hy w rat hu hD hT₀ h19 he h7 hsrc
  exact ⟨h22,h21,backward_rest g g₀ w _ (sectionT_ok hy w) hT' hD hP₀ he h7 h6 h5 hsrc⟩

#print axioms single_recover_end

theorem single_scaled_abstract (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B)
    (K : IntermediateField ℚ (secondK q)) (U V : PencilSource)
    (hU : secondV q U=secondV q A) (hV : secondV q V=secondV q B)
    (h0 : U≠0) (hm : U∈secondGenerated q K)
    (Y : (DualNumber PencilSource)[X]) (w : RowInput (DualNumber PencilSource))
    (hy : Centered Y 32) (hw : colors w) :
    let v := secondV q
    let S := secondGenerated q K
    let T := sectionT Y w
    let D := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let g := weightedGrade S U V h0 hm
    let g₀ := secondFiniteValGrade v (v A) (v B) F.small.le
    g₀.Good T → g₀.Good P → g₀.Good W → g₀.Good L →
    v w.f.fst<v A → v w.g.snd<v B → v (P.coeff 11).snd<v A*v B →
    v (P.coeff 7-P.coeff 11*D.coeff 4).snd<v A*v B → v (tenJ W P L).snd<v A*v B →
    w.a.fst/U∈S → w.b.snd/V∈S → w.d.fst∈S → Above g Y 24 → g.pure 3 (Y.coeff 19) →
    g.pure 2 (cut D P 6) → g.pure 1 (cut D P 5) → LeadingCancel g g₀ Y T →
    g.pure 2 (Y.coeff 22) ∧ g.pure 1 (Y.coeff 21) ∧
      g.pure 0 (Y.coeff 20) ∧ g.pure 2 (Y.coeff 18) ∧ g.pure 1 (Y.coeff 17) := by
  let v := secondV q
  let S := secondGenerated q K
  let g := weightedGrade S U V h0 hm
  let g₀ := secondFiniteValGrade v (v A) (v B) F.small.le
  let T := sectionT Y w
  let L := lOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let D := vOf Y T
  dsimp only
  intro hT₀ hP₀ hW₀ hL₀ hf hg e hk hj ha hb hd' high h19 h6 h5 hsrc
  have hp := zero_lt_one.trans_le F.big
  have pu : 0<v U := F.pos.trans_eq hU.symm
  have pv : 0<v V := hp.trans_eq hV.symm
  have hT : SectionOK Y w T := sectionT_ok hy _
  have rat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) c) :=
    ⟨by change (0:PencilSource)/V=0;rw [zero_div],secondGenerated_rat q K c⟩
  have small (x : DualNumber PencilSource) (hx : x.fst=0) (h : v x.snd<v A*v B) :
      g.pure 3 x := by
    refine ⟨hx,?_⟩
    change x.snd/V/U∈S
    refine secondGenerated_small q K _ ?_
    rw [map_div₀,map_div₀,div_lt_one₀ pu,div_lt_iff₀ pv,hU,hV]
    exact h
  have he : g.pure 3 (P.coeff 11) := small _ (hP₀ 11).1 e
  let J := L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g
  have hJ₀ : g₀.pure 3 J := by
    unfold J
    rw [←show L.coeff 6=w.f from hT.L6,←show L.coeff 5=w.g from hT.L5]
    exact gen_sub g₀ (gen_sub g₀ (hL₀ 3)
      (gen_mul g₀ (hW₀ 1) (hL₀ 6))) (gen_mul g₀ (hW₀ 2) (hL₀ 5))
  have hJ' : g.pure 3 J := by
    refine small _ hJ₀.1 ?_
    have hh : 2*J=tenJ W P L-P.coeff 11 := by
      unfold J
      rw [tenJ,show L.coeff 6=w.f from hT.L6,show L.coeff 5=w.g from hT.L5]
      ring
    have hh' := congrArg TrivSqZeroExt.snd hh
    change 2*J.snd+0*J.fst=(tenJ W P L).snd-(P.coeff 11).snd at hh'
    rw [zero_mul,add_zero] at hh'
    have h2 : v (2:PencilSource)=1 := secondAdic_nat_unit q 2 (by decide)
    have h := v.map_sub_lt hj e
    rwa [←hh',map_mul,h2,one_mul] at h
  obtain ⟨ha₀,hb₀,hd₀,hf₀,hg₀,_⟩ := hw
  have a : g.pure 2 w.a := ⟨by change w.a.snd/V=0;rw [ha₀,zero_div],ha⟩
  have b : g.pure 1 w.b := ⟨hb₀,hb⟩
  have d : g.pure 0 w.d := ⟨by change w.d.snd/V=0;rw [hd₀,zero_div],hd'⟩
  have f : g.pure 2 w.f := by
    refine ⟨by change w.f.snd/V=0;rw [hf₀,zero_div],?_⟩
    change w.f.fst/U∈S
    refine secondGenerated_small q K _ ?_
    rw [map_div₀,div_lt_one₀ pu,hU];exact hf
  have z : g.pure 1 w.g := by
    refine ⟨hg₀,?_⟩
    change w.g.snd/V∈S
    refine secondGenerated_small q K _ ?_
    rw [map_div₀,div_lt_one₀ pv,hV];exact hg
  have hk' : g.pure 3 (P.coeff 7-P.coeff 11*D.coeff 4) := by
    refine small _ ?_ ?_
    · rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,show (P.coeff 7).fst=0 from (hP₀ 7).1,
        show (P.coeff 11).fst=0 from (hP₀ 11).1,zero_mul,sub_zero]
    exact hk
  exact single_recover_end g g₀ hy w rat high a b d f z hJ' hk' hT₀ hP₀ he h19 h6 h5 hsrc

#print axioms single_scaled_abstract

theorem second_single_core (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (flat : SecondFlatRows q A B)
    (K : IntermediateField ℚ (secondK q)) (U V : PencilSource)
    (hU : secondV q U=secondV q A) (hV : secondV q V=secondV q B)
    (h0 : U≠0) (hm : U∈secondGenerated q K) :
    let S := secondGenerated q K
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let g := weightedGrade S U V h0 hm
    let g₀ := secondFiniteValGrade (secondV q) (secondV q A) (secondV q B) F.small.le
    secondOriginalEvenRow.a/U∈S → secondOriginalOddRow.b/V∈S →
    secondOriginalEvenRow.d∈S → Above g Y 24 → g.pure 3 (Y.coeff 19) →
    g.pure 2 (deepCut 6) → g.pure 1 (deepCut 5) → LeadingCancel g g₀ Y T →
    g.pure 2 (Y.coeff 22) ∧ g.pure 1 (Y.coeff 21) ∧
      g.pure 0 (Y.coeff 20) ∧ g.pure 2 (Y.coeff 18) ∧ g.pure 1 (Y.coeff 17) := by
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let L := lOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let D := vOf Y T
  have hp := zero_lt_one.trans_le F.big
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have gh := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b hd F.f F.g
  have gv := gh.2.2.1
  have gw := gh.2.2.2.2.1
  have hh := second_dual_heads (gw 2).1 (gw 1).1 (gv 6).1 (gv 5).1
  have hξ : secondOriginalEvenRow.x*secondFiniteActualH.snd=3*(P.coeff 11).snd := hh.2.2.2.2.1
  have hJ : (tenJ W P L).snd=2*secondFiniteActualH1.snd := hh.2.2.2.2.2.1
  have h₇ : P.coeff 7-P.coeff 11*D.coeff 4=secondFiniteActualH0 := hh.2.2.2.2.2.2.1
  have e : v (P.coeff 11).snd<v A*v B := by
    have h := F.eta
    rwa [hξ,map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul] at h
  have k : v (P.coeff 7-P.coeff 11*D.coeff 4).snd<v A*v B := by rw [h₇];exact flat.k
  have j : v (tenJ W P L).snd<v A*v B := by
    rw [hJ,map_mul,show v 2=1 from secondAdic_nat_unit q 2 (by decide),one_mul]
    exact flat.j
  unfold deepCut
  exact single_scaled_abstract q A B F K U V hU hV h0 hm Y w hy second_original_colors
    gh.1 gh.2.2.2.1 gw gh.2.2.2.2.2 flat.f flat.g e k j

#print axioms second_single_core

end
end MultiplicationBudget.BReflection.Semilinear

