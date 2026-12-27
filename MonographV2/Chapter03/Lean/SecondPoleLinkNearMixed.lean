import SecondPoleLinkTenQuadratic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem corrected_near_seven {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    let Z := Y%ₘdFactor T W t c (t*s) (t*r)
    let A := 2*W.coeff 2-V.coeff 6
    let B := 2*W.coeff 1-V.coeff 5
    let f := L.coeff 6
    let g := L.coeff 5
    let e := P.coeff 11
    let J := 2*L.coeff 3+e-2*W.coeff 1*f-2*W.coeff 2*g
    let h := P.coeff 7-e*V.coeff 4
    sevenO V W Z =
      t^2*(6*e-2*J-3*(A*g+B*f)-8*(f*r+g*s))-2*c*t*(A*r+B*s)-
      4*c*h+c*e*sevenX V W+sevenO V W O+t*sevenLin T V W P s r+
      t^2*sevenQuad T V W s r := by
  let V := vOf Y T
  let W := wOf Y T
  have h7 := low_mixed_seven hy ht hl h10 h9 t c s r
  obtain ⟨_,h5,h6,_⟩ := three_low_slots hy ht hl h10 h9 t c (t*s) (t*r)
  dsimp only [sevenO,sevenX,sevenLin,sevenA,sevenB,sevenQuad,top30,top29]
  rw [h7,h5,h6]
  ring

theorem corrected_near_ten {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let Z := Y%ₘdFactor T W t c (t*s) (t*r)
    let O := Y%ₘT
    let a := tenA V W
    let b := tenB V W
    let e := P.coeff 11
    tenCut V W Z = tenCut V W O+t*tenCut V W (lowOne T V W P s r)+
      t^2*tenCut V W (lowTwo T V W P L s r)-
      c*tenCut V W P+t^3*(tenTop V W-9*(a*r+b*s)-32*s*r)+
      c*t*(-8*tenJ W P L+16*e-6*(a*L.coeff 5+b*L.coeff 6))+
      2*c*t*tenCut V W (shiftPair s r*V) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let Z := Y%ₘdFactor T W t c (t*s) (t*r)
  let U := shiftPair s r
  have h1 : U.coeff 1=r := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow]
  have h2 : U.coeff 2=s := by unfold U shiftPair;norm_num [coeff_C_mul,coeff_X_pow,coeff_X]
  have h3 := low_mixed_three hy ht hl h10 h9 t c s r
  have h5 := low_pair_cut hy ht hl h10 h9 t c s r 5 (by decide)
  have h6 := low_pair_cut hy ht hl h10 h9 t c s r 6 (by decide)
  have hU : cut V (U*V) 3=s*(V.coeff 1-V.coeff 6*V.coeff 3)+r*V.coeff 2 := by
    unfold cut U shiftPair
    rw [add_mul,mul_assoc,mul_assoc,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,coeff_C_mul]
    have x3 : (X^2*V).coeff 3=V.coeff 1 := by
      rw [show (3:ℕ)=1+2 by decide,coeff_X_pow_mul]
    have x8 : (X^2*V).coeff 8=V.coeff 6 := by
      rw [show (8:ℕ)=6+2 by decide,coeff_X_pow_mul]
    rw [x3,x8,coeff_X_mul,coeff_X_mul,(v_top hy ht).prev (by decide)]
    ring
  dsimp only at h3 h5 h6 ⊢
  have h15 : U.coeff (5-4)=r := h1
  have h26 : U.coeff (6-4)=s := h2
  unfold tenCut
  rw [h3,h5,h6,h15,h26,hU]
  simp only [tenA,tenB,tenTop,tenJ,top30,top29,Nat.reduceSub]
  ring


#print axioms corrected_near_seven
#print axioms corrected_near_ten
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
