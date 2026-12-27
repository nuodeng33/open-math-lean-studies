import SecondPoleLinkSquareGenerated
import SecondPoleLinkRecoverLow

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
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


theorem second_mark_cancel (q : SecondActualPrime) (K : IntermediateField ℚ (secondK q))
    (n : ℕ) (hn : n≠0) (x : PencilSource)
    (h : Marked (secondGenerated q K) trueParam ((n:PencilSource)*x)) :
    Marked (secondGenerated q K) trueParam x := by
  have h₁ := secondGenerated_rat q K ((n:ℚ)⁻¹)
  rw [map_inv₀,map_natCast] at h₁
  have h₂ := Marked.mul_left h₁ h
  rwa [inv_mul_cancel_left₀ (by exact_mod_cast hn : (n:PencilSource)≠0)] at h₂

theorem second_square_recover (q : SecondActualPrime)
    (A B : PencilSource) (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (K : IntermediateField ℚ (secondK q)) (G : SecondSquareGenerated (secondGenerated q K))
    (known : ∀ j : Fin 31, squareKnown j → secondTrueY j∈secondGenerated q K) :
    ∀ j : Fin 31, 15≤j.val → secondTrueY j∈secondGenerated q K := by
  let S := secondGenerated q K
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let R := secondPureIntercept
  let v := secondV q
  have ht : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hm : trueParam∈S := secondGenerated_small q K _ (secondAdic_trueParam_small q)
  let g := sourceGrade S trueParam ht hm
  let g₀ := secondFiniteValGrade v (v A) (v B) F.small.le
  have rat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber PencilSource) c) :=
    ⟨rfl,secondGenerated_rat q K c⟩
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y w T := sectionT_ok hy _
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨hT₀,_,hV₀,hP₀,hW₀,hL₀⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le
    F.param F.big F.a F.b hd F.f F.g
  have hY₀ : g₀.Good Y := secondFinite_target_grade q A B F.small.le F.param F.big
  have hR₀ : g₀.Good R := (pure_reciprocal_pair g₀ hy hT.cent hY₀ hT₀ hV₀ hW₀).1
  obtain ⟨_,_,_,_,hξ,hJ,h₇,_⟩ := second_dual_heads (hW₀ 2).1 (hW₀ 1).1 (hV₀ 6).1 (hV₀ 5).1
  change secondOriginalEvenRow.x*secondFiniteActualH.snd=3*(P.coeff 11).snd at hξ
  change (tenJ W P L).snd=2*secondFiniteActualH1.snd at hJ
  change P.coeff 7-P.coeff 11*V.coeff 4=secondFiniteActualH0 at h₇
  have he : g.pure 3 (P.coeff 11) := by
    refine ⟨(hP₀ 11).1,second_mark_cancel q K 3 (by decide) _ ?_⟩
    change Marked S trueParam (3*(P.coeff 11).snd)
    rw [←hξ];exact G.e
  have hL : g.pure 3 (L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g) := by
    have h : g₀.pure 3 (L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g) := by
      rw [←show L.coeff 6=w.f from hT.L6,←show L.coeff 5=w.g from hT.L5,
        sub_eq_add_neg,sub_eq_add_neg]
      exact g₀.add (g₀.add (hL₀ 3) (g₀.neg (g₀.period (by decide) (g₀.mul (hW₀ 1) (hL₀ 6)))))
        (g₀.neg (g₀.period (by decide) (g₀.mul (hW₀ 2) (hL₀ 5))))
    refine ⟨h.1,second_mark_cancel q K 2 (by decide) _ ?_⟩
    have hh : 2*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g)=tenJ W P L-P.coeff 11 := by
      rw [tenJ,show L.coeff 6=w.f from hT.L6,show L.coeff 5=w.g from hT.L5]
      ring
    have hh' := congrArg TrivSqZeroExt.snd hh
    change 2*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g).snd+
      0*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g).fst=(tenJ W P L).snd-(P.coeff 11).snd at hh'
    rw [zero_mul,add_zero,hJ] at hh'
    change Marked S trueParam (2*(L.coeff 3-W.coeff 1*w.f-W.coeff 2*w.g).snd)
    rw [hh',sub_eq_add_neg]
    exact Marked.add (Marked.mul_left (show (2:PencilSource)∈S from natCast_mem S 2) G.j) (Marked.neg he.2)
  have label (j : Fin 31) (hj : squareKnown j) : g.pure j.val (Y.coeff j.val) :=
    (second_source_label S ht hm j).mpr (known j hj)
  have high : Above g Y 24 := by
    intro i hi
    rcases lt_or_ge i 31 with h|h
    · let j : Fin 31 := ⟨i,h⟩
      by_cases hj : j=27
      · exact (second_source_label S ht hm j).mpr (by rw [hj];exact G.n)
      have hh : ∀ k : Fin 31, 24≤k.val → k≠27 → squareKnown k := by unfold squareKnown; decide +kernel
      exact label j (hh j hi hj)
    rcases lt_trichotomy i 32 with h'|rfl|h'
    · rw [show i=32-1 by omega,hy.prev (by decide)]
      exact g.zero _
    · rw [hy.top];exact g.period (by decide) g.one
    rw [coeff_eq_zero_of_natDegree_lt (hy.degree.trans_lt h')]
    exact g.zero _
  obtain ⟨ha,hb,hd',hf,hg,_⟩ := second_original_colors
  obtain ⟨h21,hT'⟩ := recover_section g hy w rat high ⟨ha,G.a⟩ ⟨hb,G.b⟩
    ⟨hd',G.d⟩ ⟨hf,G.f⟩ ⟨hg,G.g⟩ (label 22 (by unfold squareKnown;decide))
    (label 21 (by unfold squareKnown;decide)) he hL
  have h20 : Above g Y 20 := h21.lower (k:=20) (label 20 (by unfold squareKnown;decide))
  have hV : g.Good V := high.v hT' hT.cent
  have hW : g.Good W := (g.good_div_mod _ _ hT' hV (v_top hy hT.cent).monic
    (by rw [(v_top hy hT.cent).degree])).1
  have h7 : g.pure 3 (P.coeff 7) := by
    have h0 : g.pure 3 secondFiniteActualH0 := by
      refine ⟨?_,G.k⟩
      rw [←h₇,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,
        show (P.coeff 7).fst=0 from (hP₀ 7).1,show (P.coeff 11).fst=0 from he.1,zero_mul,sub_zero]
    have hh := g.add h0 (g.period (by decide) (g.mul he (hV 4)))
    rwa [←h₇,sub_add_cancel] at hh
  have h6 : g.pure 2 (R.coeff 6) := ⟨(hR₀ 6).1,G.c⟩
  have h5 : g.pure 1 (R.coeff 5) := ⟨(hR₀ 5).1,G.r⟩
  have h3 : g.pure 3 (R.coeff 3) := by
    have hC : g.pure 3 (farCoeff V W R) := ⟨(farCoeff_good g₀ hV₀ hW₀ hR₀).1,G.m⟩
    have h2 : g.pure 0 (2:DualNumber PencilSource) := by
      rw [←map_ofNat (algebraMap ℚ (DualNumber PencilSource)) 2];exact rat _
    have h3 : g.pure 0 (3:DualNumber PencilSource) := by
      rw [←map_ofNat (algebraMap ℚ (DualNumber PencilSource)) 3];exact rat _
    have h30 : g.pure 2 (top30 V W) :=
      g.add (g.period (by decide) (g.mul h3 (hV 6))) (g.mul h2 (hW 2))
    have h29 : g.pure 1 (top29 V W) :=
      g.add (g.period (by decide) (g.mul h3 (hV 5))) (g.mul h2 (hW 1))
    have h8 := g.add (g.add hC (g.mul h29 h6)) (g.mul h30 h5)
    rw [farCoeff,sub_add_cancel,sub_add_cancel] at h8
    have h' := g.mul (rat (1/8)) h8
    rw [←mul_assoc,←map_ofNat (algebraMap ℚ (DualNumber PencilSource)) 8,
      ←map_mul,show (1/8:ℚ)*8=1 by norm_num,map_one,one_mul] at h'
    exact h'
  have hh := recover_low g hy hT.cent h20 hT' (label 16 (by unfold squareKnown;decide)) h7 h6 h5 h3
  exact fun j hj => (second_source_label S ht hm j).mp (hh j.val hj)

#print axioms second_mark_cancel
#print axioms second_square_recover


end
end MultiplicationBudget.BReflection.Semilinear

