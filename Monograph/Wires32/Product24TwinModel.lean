module

public import MatrixCertificates.MultiplicationRank32Model

@[expose] public section

namespace MultiplicationBudget.Product24Twins
open Chart

/-- Evaluate sixteen times the ordinary wire at 256 x with weights given by
integer numerators over 16. Each nonconstant register has been divided by 256.
In the conjugate real form the fifth register is a sum of two squares. -/
def scaled {R : Type*} [One R] [Add R] [Mul R]
    (twist : Bool) (s : R) (w : Fin 35 → R) (x : R) : R :=
  let a := s*s*x*x
  let b := (s*a+w 0*x)*(s*a+w 1*x)
  let c := (s*b+w 2*x+w 3*a)*(s*b+w 4*x+w 5*a)
  let d := (s*b+w 6*x+w 7*a)*(s*c+w 8*x+w 9*a+w 10*b)
  let u := w 11*x+w 12*a+w 13*b+w 14*c
  let v := w 15*x+w 16*a+w 17*b+w 18*c
  let h := s*d+u
  let e := if twist then h*h+v*v else h*(s*d+v)
  let f := (s*c+w 19*x+w 20*a+w 21*b)*(s*e+w 22*x+w 23*a+w 24*b+w 25*c+w 26*d)
  w 27 + (s*s)*(w 28*x+w 29*a+w 30*b+w 31*c+w 32*d+w 33*e+w 34*f)

theorem scaled_map {R S : Type*} [One R] [Add R] [Mul R] [One S] [Add S] [Mul S]
    (twist : Bool) (g : R → S) (hadd : ∀ a b, g (a+b)=g a+g b)
    (hmul : ∀ a b, g (a*b)=g a*g b) (s : R) (w : Fin 35 → R) (x : R) :
    g (scaled twist s w x) = scaled twist (g s) (g ∘ w) (g x) := by
  cases twist <;> simp only [scaled, Bool.false_eq_true, ite_false, ite_true, hadd,hmul, Function.comp_apply]

def splitOrigin : Fin 35 → ℤ := ![0,0,-192,-40,192,-56,32,32,-568,2496,-56,112,9760,-1309,60,-80,9824,-1341,60,0,2880,20,-112,-39152,5332,-240,-64,32,16,-2288,2722,-24,-32,0,16]
def twistOrigin : Fin 35 → ℤ := ![0,0,-192,-40,192,-56,32,32,-568,2496,-56,16,9792,-1325,60,-96,-64,16,0,0,2880,20,-112,-44912,5292,-272,-64,32,16,-2288,2722,-24,-32,0,16]
def num (t : Bool) := if t then twistOrigin else splitOrigin
def activeIndex (i : Fin 35) : Option (Fin 33) :=
  if i=0 then some 0 else if i=1 then none else if i=2 then some 1
  else if i=3 then some 3 else some ⟨i.val-2,by omega⟩
def evalIndex (i : Fin 33) : ℕ := (i.val*58) % 101
def twinJet (t : Bool) (K : Type*) [Ring K] (j : Fin 33) (i : Fin 35) : Jet K :=
  ⟨(num t i : K), if activeIndex i = some j then 1 else 0⟩
def twinJac (t : Bool) (K : Type*) [Ring K] : Matrix (Fin 33) (Fin 33) K :=
  fun i j => (scaled t (⟨16,0⟩ : Jet K) (twinJet t K j) ⟨(evalIndex i : K),0⟩).slope

theorem twinJac_map {A B : Type*} [Ring A] [Ring B] (t : Bool) (g : A →+* B) :
    g.mapMatrix (twinJac t A) = twinJac t B := by
  ext i j
  have h := scaled_map t (mapJet g)
    (fun a b=>by apply Jet.mk.injEq .. |>.mpr; exact ⟨map_add g _ _,map_add g _ _⟩)
    (fun a b=>by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul g _ _,?_⟩
      change g (a.val*b.slope+a.slope*b.val)=g a.val*g b.slope+g a.slope*g b.val
      simp)
    (⟨16,0⟩ : Jet A) (twinJet t A j) ⟨(evalIndex i : A),0⟩
  have hw : mapJet g ∘ twinJet t A j = twinJet t B j := by
    funext u
    by_cases h : activeIndex u=some j <;> simp [mapJet,twinJet,h,Function.comp_apply]
  rw [hw] at h
  have sixteen : g (16:A) = 16 := map_ofNat g 16
  simpa [mapJet,twinJac,sixteen] using congrArg Jet.slope h

end MultiplicationBudget.Product24Twins
