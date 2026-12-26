import FourRawProduct
open Set MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2000000
abbrev GoodProduct := {x : ProductChart // chartGood x.2.2}
abbrev ChartCore := {x : ChSpace // x∈coreOpen}

def productCore (x : GoodProduct) : ChSpace :=
  (![x.val.1.1.val,x.val.2.2.2.2.1,x.val.2.1.1.val 0,x.val.2.1.1.val 1,x.val.2.1.1.val 2,x.val.2.1.1.val 3,x.val.2.1.1.val 4,x.val.2.1.1.val 5,x.val.2.1.1.val 6,x.val.2.1.1.val 7],
   ![x.val.1.2.1,x.val.1.2.2.1 0,x.val.1.2.2.1 1,x.val.1.2.2.1 2,x.val.1.2.2.1 3,x.val.1.2.2.1 4,x.val.1.2.2.1 5,x.val.1.2.2.2 0,x.val.1.2.2.2 1,x.val.1.2.2.2 2,x.val.1.2.2.2 3,x.val.2.1.2.1 0,x.val.2.1.2.1 1,x.val.2.1.2.1 2,x.val.2.1.2.1 3,x.val.2.1.2.1 4,x.val.2.1.2.1 5,x.val.2.1.2.1 6,x.val.2.1.2.1 7,x.val.2.1.2.1 8,x.val.2.1.2.1 9,x.val.2.1.2.1 10,x.val.2.1.2.1 11,x.val.2.1.2.1 12,x.val.2.1.2.1 13,x.val.2.1.2.1 14,x.val.2.1.2.1 15,x.val.2.1.2.1 16,x.val.2.1.2.1 17,x.val.2.1.2.1 18,x.val.2.1.2.1 19,x.val.2.1.2.2 0,x.val.2.1.2.2 1,x.val.2.1.2.2 2,x.val.2.1.2.2 3,x.val.2.1.2.2 4,x.val.2.1.2.2 5,x.val.2.1.2.2 6,x.val.2.1.2.2 7,x.val.2.1.2.2 8],
   ((x.val.2.2.1,x.val.2.2.2.1),(x.val.2.2.2.2.2.1,x.val.2.2.2.2.2.2)))

theorem productCore_good (x : GoodProduct) : productCore x∈coreOpen := by
  refine ⟨fun i => ?_,x.property.2⟩
  fin_cases i
  · exact x.val.1.1.property
  · exact x.property.1
  all_goals exact x.val.2.1.1.property.1 _

def chartScale (x : ChartCore) : ScaleSource 4 :=
  ⟨fun k : ℕ => if hk : k<8 then x.val.1 ⟨k+2,by omega⟩ else 1,
    (fun k => by dsimp; split; exact x.property.1 _; norm_num),
    (fun k hk => by simp [show ¬k<8 by omega])⟩

def coreProduct (x : ChartCore) : ProductChart :=
  let s := x.val.1
  let f := x.val.2.1
  let p := x.val.2.2
  ((⟨s 0,x.property.1 0⟩, f 0, (fun i=>f ⟨i.val+1,by omega⟩),
    (fun i=>f ⟨i.val+7,by omega⟩)),
   (chartScale x,(fun i=>f ⟨i.val+11,by omega⟩),(fun i=>f ⟨i.val+31,by omega⟩)),
   (p.1.1,p.1.2,s 1,p.2.1,p.2.2))

theorem coreProduct_good (x : ChartCore) : chartGood (coreProduct x).2.2 :=
  ⟨x.property.1 1,x.property.2⟩

def goodToCore (x : GoodProduct) : ChartCore := ⟨productCore x,productCore_good x⟩
def coreToGood (x : ChartCore) : GoodProduct := ⟨coreProduct x,coreProduct_good x⟩

theorem core_left (x : GoodProduct) : coreToGood (goodToCore x)=x := by
  apply Subtype.ext
  rcases x with ⟨⟨⟨l,a,h,r⟩,⟨sc,pad,p⟩,s,t,e,F,G⟩,hg⟩
  apply Prod.ext
  · apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i<8
      · interval_cases i <;> rfl
      · have hs := sc.property.2 i (by omega)
        simp [coreToGood,coreProduct,goodToCore,chartScale,hi,hs]
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  · rfl

theorem core_right (x : ChartCore) : goodToCore (coreToGood x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · rfl

theorem chartScale_cont : Continuous chartScale := by
  unfold chartScale
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  split
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_subtypeVal)
  · exact continuous_const

def goodProductCoreHomeo : GoodProduct ≃ₜ ChartCore where
  toFun := goodToCore
  invFun := coreToGood
  left_inv := core_left
  right_inv := core_right
  continuous_toFun := by
    unfold goodToCore productCore
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      have hs : Continuous (fun x : GoodProduct => x.val.2.1.1.val) := by
        exact continuous_subtypeVal.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).comp continuous_subtypeVal)
      have hs_i (j : ℕ) : Continuous fun x : GoodProduct => x.val.2.1.1.val j := (continuous_apply j).comp hs
      fin_cases i <;> simp <;> fun_prop
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    · fun_prop
  continuous_invFun := by
    unfold coreToGood coreProduct
    apply Continuous.subtype_mk
    repeat' apply Continuous.prodMk
    all_goals first | exact chartScale_cont | (apply Continuous.subtype_mk; fun_prop) |
      (apply continuous_pi; intro i; fun_prop) | fun_prop

#print axioms goodProductCoreHomeo
end
end MF01.FourBoundary
