import FourRawHomeo
open MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

abbrev BaseFree := NZ × ℝ × (Fin 6→ℝ) × Free4
abbrev Passive := ScaleSource 4 × (Fin 20→ℝ) × (Fin 9→ℝ)
abbrev ProductChart := BaseFree × Passive × Five
def productForward (x : RawChart) : ProductChart :=
  let c := x.1.2.2.1
  let p := x.1.2.2.2.1
  let H := x.1.2.2.2.2.1
  let D := x.1.2.2.2.2.2.1
  let cc := x.1.2.2.2.2.2.2.1
  let R := x.1.2.2.2.2.2.2.2
  ((x.1.1,c 0,![H 0,H 1,H 2,H 3,p 1,p 0],R),
    (x.2,x.1.2.1,![c 1,c 2,c 3,c 4,c 5,p 4,p 5,D 0,cc]),
    (p 2,p 3,D 3,D 2,D 1))

def productBackward (x : ProductChart) : RawChart :=
  let l := x.1.1
  let a := x.1.2.1
  let h := x.1.2.2.1
  let r := x.1.2.2.2
  let scales := x.2.1.1
  let pad := x.2.1.2.1
  let p := x.2.1.2.2
  let q := x.2.2
  let c : Six := ![a,p 0,p 1,p 2,p 3,p 4]
  let c3 : Six := ![h 5,h 4,q.1,q.2.1,p 5,p 6]
  let H : Free4 := ![h 0,h 1,h 2,h 3]
  let D : Free4 := ![p 7,q.2.2.2.2,q.2.2.2.1,q.2.2.1]
  ((l,pad,c,c3,H,D,p 8,r),scales)

theorem productForward_left (x : RawChart) : productBackward (productForward x)=x := by
  rcases x with ⟨⟨l,pad,c,p,H,D,cc,R⟩,sc⟩
  simp [productForward,productBackward]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl
theorem productForward_right (x : ProductChart) : productForward (productBackward x)=x := by
  rcases x with ⟨⟨l,a,h,r⟩,⟨sc,pad,p⟩,s,t,e,F,G⟩
  simp [productForward,productBackward]
  refine ⟨?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem productForward_cont : Continuous productForward := by
  unfold productForward
  repeat' apply Continuous.prodMk
  all_goals first | (apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop) | fun_prop
theorem productBackward_cont : Continuous productBackward := by
  unfold productBackward
  repeat' apply Continuous.prodMk
  all_goals first | (apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop) | fun_prop

def rawProductChartHomeo : RawChart ≃ₜ ProductChart where
  toFun := productForward
  invFun := productBackward
  left_inv := productForward_left
  right_inv := productForward_right
  continuous_toFun := productForward_cont
  continuous_invFun := productBackward_cont

def fullProductHomeo : RawDomain ≃ₜ ProductChart := rawChartHomeo.trans rawProductChartHomeo

def productOut (x : ProductChart) : OutChart :=
  (x.1.1,x.1.2.1,(x.1.2.2.1,x.1.2.2.2,chart x.2.2))
theorem productOut_forward (x : RawChart) : productOut (productForward x)=getOutChart x := rfl

theorem raw_to_product_output (z : RawDomain) :
    rawMap 4 z.val=outputEncode (productOut (fullProductHomeo z)) := by
  rw [raw_to_chart_output]
  rfl

#print axioms rawProductChartHomeo
#print axioms fullProductHomeo
#print axioms raw_to_product_output
end
end MF01.FourBoundary
