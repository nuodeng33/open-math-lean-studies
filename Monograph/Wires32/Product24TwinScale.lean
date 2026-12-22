module

public import Wires32.Product24TwinModel

@[expose] public section

namespace MultiplicationBudget.Product24Twins

private theorem scale_pair {K : Type*} [CommRing K] (t : Bool) (s d u v : K) :
    (if t then (s*s*d+s*s*u)*(s*s*d+s*s*u)+(s*s*v)*(s*s*v)
     else (s*s*d+s*s*u)*(s*s*d+s*s*v)) =
      s*s*(if t then (s*d+s*u)*(s*d+s*u)+(s*v)*(s*v)
           else (s*d+s*u)*(s*d+s*v)) := by
  cases t <;> simp <;> ring

/-- Clearing the dyadic weights and rescaling the evaluation argument preserves
every coefficient. The same identity covers both real forms of the fifth gate. -/
theorem scaled_homogeneous {K : Type*} [CommRing K] (t : Bool)
    (s : K) (w : Fin 35 → K) (x : K) :
    scaled t s (fun i => s*w i) x = s * scaled t 1 w (s*s*x) := by
  let q := s*s
  let a := s*s*x*x
  let b := (s*a+s*w 0*x)*(s*a+s*w 1*x)
  let c := (s*b+s*w 2*x+s*w 3*a)*(s*b+s*w 4*x+s*w 5*a)
  let d := (s*b+s*w 6*x+s*w 7*a)*(s*c+s*w 8*x+s*w 9*a+s*w 10*b)
  let u := w 11*x+w 12*a+w 13*b+w 14*c
  let v := w 15*x+w 16*a+w 17*b+w 18*c
  let e := if t then (s*d+(s*w 11*x+s*w 12*a+s*w 13*b+s*w 14*c))*
    (s*d+(s*w 11*x+s*w 12*a+s*w 13*b+s*w 14*c))+
    (s*w 15*x+s*w 16*a+s*w 17*b+s*w 18*c)*(s*w 15*x+s*w 16*a+s*w 17*b+s*w 18*c)
    else (s*d+(s*w 11*x+s*w 12*a+s*w 13*b+s*w 14*c))*(s*d+(s*w 15*x+s*w 16*a+s*w 17*b+s*w 18*c))
  let f := (s*c+s*w 19*x+s*w 20*a+s*w 21*b)*(s*e+s*w 22*x+s*w 23*a+s*w 24*b+s*w 25*c+s*w 26*d)
  have ha : (q*x)*(q*x)=q*a := by dsimp only [q,a]; ring
  have hb : (q*a+w 0*(q*x))*(q*a+w 1*(q*x))=q*b := by dsimp only [q,b]; ring
  have hc : (q*b+w 2*(q*x)+w 3*(q*a))*(q*b+w 4*(q*x)+w 5*(q*a))=q*c := by dsimp only [q,c]; ring
  have hd : (q*b+w 6*(q*x)+w 7*(q*a))*(q*c+w 8*(q*x)+w 9*(q*a)+w 10*(q*b))=q*d := by dsimp only [q,d]; ring
  have hu : w 11*(q*x)+w 12*(q*a)+w 13*(q*b)+w 14*(q*c)=q*u := by dsimp only [u]; ring
  have hv : w 15*(q*x)+w 16*(q*a)+w 17*(q*b)+w 18*(q*c)=q*v := by dsimp only [v]; ring
  have he : (if t then (q*d+q*u)*(q*d+q*u)+(q*v)*(q*v) else (q*d+q*u)*(q*d+q*v)) = q*e := by
    have su : s*w 11*x+s*w 12*a+s*w 13*b+s*w 14*c=s*u := by dsimp only [u]; ring
    have sv : s*w 15*x+s*w 16*a+s*w 17*b+s*w 18*c=s*v := by dsimp only [v]; ring
    dsimp only [e]
    rw [su,sv]
    exact scale_pair t s d u v
  have hf : (q*c+w 19*(q*x)+w 20*(q*a)+w 21*(q*b))*
      (q*e+w 22*(q*x)+w 23*(q*a)+w 24*(q*b)+w 25*(q*c)+w 26*(q*d))=q*f := by dsimp only [q,f]; ring
  change s*w 27 + q*(s*w 28*x+s*w 29*a+s*w 30*b+s*w 31*c+s*w 32*d+s*w 33*e+s*w 34*f) =
    s*scaled t 1 w (q*x)
  simp only [scaled,one_mul,ha,hb,hc,hd,hu,hv,he,hf]
  ring

end MultiplicationBudget.Product24Twins
