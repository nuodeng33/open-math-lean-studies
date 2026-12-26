import FourComponents
import FourRawChart
open Polynomial
namespace MF01.FourBoundary
noncomputable section
abbrev Free4 := Fin 4 → ℝ
abbrev Shape9 := Fin 9 → ℝ
-- parameter order: A,B,s,t,e,F,G,d,c.
def Hchange (q : Shape9) (u : Free4) : Free4 :=
  ![u 0 + q 8/2-(q 4)^2/2,u 1,
    u 2+(q 1/2)^2-(q 3)^2,u 3+(q 0/2)^2-(q 2)^2]

def HunChange (q : Shape9) (h : Free4) : Free4 :=
  ![h 0 - q 8/2+(q 4)^2/2,h 1,
    h 2-(q 1/2)^2+(q 3)^2,h 3-(q 0/2)^2+(q 2)^2]

def Rchange (q : Shape9) (u p : Free4) : Free4 :=
  let h := Hchange q u
  let e := q 4
  let d := q 7
  let c := q 8
  let f := q 5+e*q 0/2
  let g := q 6+e*q 1/2
  ![p 0-d^2-c*u 0-c^2/4+e^4/4+e^2*h 0,
    p 1-2*d*g-c*u 1+e^2*h 1,
    p 2-2*d*f-c*u 2+e^2*h 2-g^2,
    p 3-2*d*e-c*u 3+e^2*h 3-f^2]

def RunChange (q : Shape9) (h r : Free4) : Free4 :=
  let u := HunChange q h
  let e := q 4
  let d := q 7
  let c := q 8
  let f := q 5+e*q 0/2
  let g := q 6+e*q 1/2
  ![r 0+d^2+c*u 0+c^2/4-e^4/4-e^2*h 0,
    r 1+2*d*g+c*u 1-e^2*h 1,
    r 2+2*d*f+c*u 2-e^2*h 2+g^2,
    r 3+2*d*e+c*u 3-e^2*h 3+f^2]

theorem Hchange_left (q : Shape9) (u : Free4) : HunChange q (Hchange q u) = u := by
  funext i; fin_cases i <;> simp [HunChange,Hchange] <;> ring

theorem Hchange_right (q : Shape9) (h : Free4) : Hchange q (HunChange q h) = h := by
  funext i; fin_cases i <;> simp [HunChange,Hchange] <;> ring

theorem Rchange_left (q : Shape9) (u p : Free4) :
    RunChange q (Hchange q u) (Rchange q u p)=p := by
  unfold RunChange
  rw [Hchange_left]
  funext i; fin_cases i <;> simp [Rchange] <;> ring

theorem Rchange_right (q : Shape9) (h r : Free4) :
    Rchange q (HunChange q h) (RunChange q h r)=r := by
  unfold Rchange
  rw [Hchange_right]
  funext i; fin_cases i <;> simp [RunChange] <;> ring

theorem continuous_Hchange : Continuous fun x : Shape9×Free4 => Hchange x.1 x.2 := by
  unfold Hchange; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_HunChange : Continuous fun x : Shape9×Free4 => HunChange x.1 x.2 := by
  unfold HunChange; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_Rchange : Continuous fun x : Shape9×Free4×Free4 => Rchange x.1 x.2.1 x.2.2 := by
  unfold Rchange
  have h : Continuous fun x : Shape9×Free4×Free4 => Hchange x.1 x.2.1 :=
    continuous_Hchange.comp (continuous_fst.prodMk continuous_snd.fst)
  have hi (i : Fin 4) : Continuous fun x : Shape9×Free4×Free4 => Hchange x.1 x.2.1 i :=
    (continuous_apply i).comp h
  apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_RunChange : Continuous fun x : Shape9×Free4×Free4 => RunChange x.1 x.2.1 x.2.2 := by
  unfold RunChange
  have h : Continuous fun x : Shape9×Free4×Free4 => HunChange x.1 x.2.1 :=
    continuous_HunChange.comp (continuous_fst.prodMk continuous_snd.fst)
  have hi (i : Fin 4) : Continuous fun x : Shape9×Free4×Free4 => HunChange x.1 x.2.1 i :=
    (continuous_apply i).comp h
  apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

def normalizedFreeHomeo : (Shape9×Free4×Free4) ≃ₜ (Shape9×Free4×Free4) where
  toFun x := (x.1,Hchange x.1 x.2.1,Rchange x.1 x.2.1 x.2.2)
  invFun x := (x.1,HunChange x.1 x.2.1,RunChange x.1 x.2.1 x.2.2)
  left_inv x := by simp [Hchange_left,Rchange_left]
  right_inv x := by simp [Hchange_right,Rchange_right]
  continuous_toFun := continuous_fst.prodMk (continuous_Hchange.comp (continuous_fst.prodMk continuous_snd.fst) |>.prodMk continuous_Rchange)
  continuous_invFun := continuous_fst.prodMk (continuous_HunChange.comp (continuous_fst.prodMk continuous_snd.fst) |>.prodMk continuous_RunChange)

#print axioms normalizedFreeHomeo
end
end MF01.FourBoundary
