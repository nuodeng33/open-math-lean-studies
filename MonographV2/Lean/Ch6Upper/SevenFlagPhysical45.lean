module
public import Ch6Upper.SevenFlagModel45
public import MatrixCertificates.Degree30Membership
public import Mathlib.Tactic

@[expose] public section
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget MultiplicationBudget.Degree30
noncomputable section

/-- Genuine linear combinations of the original polynomial registers. -/
def flagPolyLin : List ℝ → List ℝ[X] → ℝ[X]
  | a::as, p::ps => C a * p + flagPolyLin as ps
  | _, _ => 0

def flagQPhys (w : Fin 45 → ℝ) : ℝ[X] := X^4 + C (w 0)*X^3

def flagRPhys (w : Fin 45 → ℝ) : ℝ[X] :=
  X^8 + C (2*w 0)*X^7 + C (w 1)*X^6 + C (w 2)*X^5 + C (w 3)*X^3

def flagTPhys (w : Fin 45 → ℝ) : List ℝ[X] := [X,X^2,flagQPhys w,flagRPhys w]

def flagHPhys (w : Fin 45 → ℝ) : ℝ[X] :=
  (flagRPhys w+flagPolyLin [w 4,w 5,w 6] [X,X^2,flagQPhys w]) *
    (flagQPhys w+flagPolyLin [w 7,w 8] [X,X^2])

def flagB1Phys (w : Fin 45 → ℝ) : ℝ[X] :=
  (flagHPhys w+flagPolyLin [w 9,w 10,w 11,w 12] (flagTPhys w)) *
    (flagHPhys w+flagPolyLin [w 13,w 14,w 15,w 16] (flagTPhys w))

def flagB2Phys (w : Fin 45 → ℝ) : ℝ[X] :=
  (flagHPhys w+flagPolyLin [w 17,w 18,w 19,w 20] (flagTPhys w)) *
    (flagHPhys w+flagPolyLin [w 21,w 22,w 23,w 24] (flagTPhys w))

def flagDPhys (w : Fin 45 → ℝ) : ℝ[X] := flagB2Phys w-flagB1Phys w

def flagWPhys (w : Fin 45 → ℝ) : List ℝ[X] := [1,X,X^2,flagQPhys w,flagRPhys w,flagHPhys w]

def flagFPhys (w : Fin 45 → ℝ) : ℝ[X] :=
  flagB1Phys w + C (w 25)*flagDPhys w + flagPolyLin [w 27,w 28,w 29,w 30,w 31,w 32] (flagWPhys w)

def flagGPhys (w : Fin 45 → ℝ) : ℝ[X] :=
  flagDPhys w + flagPolyLin [w 33,w 34,w 35,w 36,w 37,w 38] (flagWPhys w)

def flagYPhys (w : Fin 45 → ℝ) : ℝ[X] :=
  C (w 26)*(flagFPhys w*flagGPhys w)+flagPolyLin [w 39,w 40,w 41,w 42,w 43,w 44] (flagWPhys w)

private theorem flagReadLin (a : List ℝ) (p : List (List ℝ)) :
    readPoly (flagLin a p) = flagPolyLin a (p.map readPoly) := by
  induction a generalizing p with
  | nil => simp [flagLin,flagPolyLin,readPoly]
  | cons x xs ih =>
    cases p with
    | nil => simp [flagLin,flagPolyLin,readPoly]
    | cons y ys => simp only [flagLin,flagPolyLin,List.map_cons,read_add,read_scale,smul_eq_C_mul,ih]

private theorem flagReadOne : readPoly ([1] : List ℝ) = (1:ℝ[X]) := by simp [readPoly]
private theorem flagReadX : readPoly ([0,1] : List ℝ) = (X:ℝ[X]) := by simp [readPoly]
private theorem flagReadX2 : readPoly ([0,0,1] : List ℝ) = (X^2:ℝ[X]) := by simp [readPoly,pow_two]
private theorem flagReadQ (w : Fin 45 → ℝ) : readPoly (flagQ w) = flagQPhys w := by
  simp [flagQ,flagQPhys,readPoly]; ring
private theorem flagReadR (w : Fin 45 → ℝ) : readPoly (flagR w) = flagRPhys w := by
  simp [flagR,flagRPhys,readPoly,map_add,map_mul,Polynomial.C_ofNat]; ring

/-- Exact agreement of the actual list interpreter with the printed Eq.2 and λ. -/
theorem flag44Parts_eq_physical (w : Fin 45 → ℝ) :
    readPoly (flag44Parts w).1 = flagYPhys w ∧ readPoly (flag44Parts w).2 = flagDPhys w := by
  unfold flag44Parts flagYPhys flagFPhys flagGPhys flagWPhys flagDPhys flagB1Phys flagB2Phys flagHPhys flagTPhys
  dsimp only
  simp only [read_add,read_mul,read_scale,smul_eq_C_mul,flagReadLin,List.map_cons,List.map_nil,
    flagReadOne,flagReadX,flagReadX2,flagReadQ,flagReadR,map_neg,map_one,neg_one_mul,sub_eq_add_neg]
  exact ⟨trivial,trivial⟩

/-- Real evaluation of the formal output coordinate is exactly the
corresponding coefficient of the original physical Eq.2 chart. -/
theorem flag44_coordinate_physical (w : Fin 45 → ℝ) (i : Fin 45) :
    MvPolynomial.eval w (flag44Values MvPolynomial.X i) = (flagYPhys w).coeff i.val := by
  let P := fun (p : MvPolynomial (Fin 45) ℝ) (a : ℝ) => MvPolynomial.eval w p = a
  have hz : P 0 0 := by simp [P]
  have ho : P 1 1 := by simp [P]
  have hn : P (-1) (-1) := by simp [P]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h1 h2; unfold P at *; rw [map_add,h1,h2]
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h1 h2; unfold P at *; rw [map_mul,h1,h2]
  have h : ∀ j, P (MvPolynomial.X j) (w j) := by intro j; simp [P]
  have he := flag44Values_rel P hz ho hn ha hm MvPolynomial.X w h i
  change MvPolynomial.eval w (flag44Values MvPolynomial.X i) = flag44Values w i at he
  rw [he,←(flag44Parts_eq_physical w).1,read_coeff]; rfl

private theorem flagCMul_mem (V : Space ℝ) (a : ℝ) {p : ℝ[X]} (h : p∈V) : C a*p∈V := by
  rw [←smul_eq_C_mul]; exact V.smul_mem a h
private theorem flagPolyLin_mem (V : Space ℝ) (a : List ℝ) (ps : List ℝ[X])
    (h : ∀ p∈ps,p∈V) : flagPolyLin a ps∈V := by
  induction a generalizing ps with
  | nil => exact V.zero_mem
  | cons x xs ih =>
    cases ps with
    | nil => exact V.zero_mem
    | cons y ys =>
      exact V.add_mem (flagCMul_mem V x (h y (by simp))) (ih ys (fun p hp => h p (by simp [hp])))

private theorem flagUseProduct {V : Space ℝ} {a b p : ℝ[X]} {n : ℕ}
    (ha : a∈V) (hb : b∈V)
    (after : ∀ W : Space ℝ, V≤W → a*b∈W → Computes W n p) : Computes V (n+1) p := by
  apply Computes.gate ha hb
  exact after _ le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))

/-- The third normalized register can be realized with distinct u,w,
with u−w=1 and the required three exact coefficients. -/
theorem flagR_realization (w : Fin 45 → ℝ) : ∃ u v s z : ℝ, u≠s ∧
    (flagQPhys w+C u*X^2+C v*X)*(flagQPhys w+C s*X^2+C z*X) =
      flagRPhys w+C (u*s+w 0*(v+z))*flagQPhys w+C (v*z)*X^2 := by
  let S := w 1-(w 0)^2
  let B := w 2-w 0*S
  let u := (S+1)/2
  let s := (S-1)/2
  let v := u*B-w 0*(u*s+w 0*B)-w 3
  let z := B-v
  refine ⟨u,v,s,z,?_,?_⟩
  · unfold u s; linarith
  · have hus : u+s=S := by unfold u s; ring
    have hvz : v+z=B := by unfold z; ring
    have ha : (w 0)^2+u+s=w 1 := by rw [add_assoc,hus]; unfold S; ring
    have hb : w 0*(u+s)+v+z=w 2 := by rw [add_assoc,hus,hvz]; unfold B; ring
    have hc : u*z+s*v=w 3+w 0*(u*s+w 0*(v+z)) := by
      rw [hvz]
      unfold z v u s
      ring
    calc
      _ = X^8+C (2*w 0)*X^7+C ((w 0)^2+u+s)*X^6+
          C (w 0*(u+s)+v+z)*X^5+C (u*s+w 0*(v+z))*X^4+C (u*z+s*v)*X^3+C (v*z)*X^2 := by
        unfold flagQPhys
        simp only [map_add,map_mul,map_pow,map_ofNat]
        ring
      _ = _ := by
        rw [ha,hb,hc]
        unfold flagRPhys flagQPhys
        simp only [map_add,map_mul]
        ring

/-- Every actual normalized chart value is realized by at most the same
seven products in the same chronological order. No generic-fiber assumption. -/
theorem flagYPhys_computes (w : Fin 45 → ℝ) : Computes (inputs ℝ) 7 (flagYPhys w) := by
  obtain ⟨u,v,s,z,_,hR⟩ := flagR_realization w
  have hx : (X:ℝ[X])∈inputs ℝ := Submodule.subset_span (by simp)
  have h1 : (1:ℝ[X])∈inputs ℝ := Submodule.subset_span (by simp)
  apply flagUseProduct hx hx (n:=6)
  intro V1 h01 hxx
  have hX1 := h01 hx
  have hone1 := h01 h1
  have hX2 : (X^2:ℝ[X])∈V1 := by simpa [pow_two] using hxx
  have hq2 := V1.add_mem hX2 (flagCMul_mem V1 (w 0) hX1)
  apply flagUseProduct hX2 hq2 (n:=5)
  intro V2 h12 hQprod
  have hXv := h12 hX1
  have hX2v := h12 hX2
  have h1v := h12 hone1
  have hQ : flagQPhys w∈V2 := by
    rw [show flagQPhys w = X^2*(X^2+C (w 0)*X) by unfold flagQPhys;ring]
    exact hQprod
  have hf := V2.add_mem (V2.add_mem hQ (flagCMul_mem V2 u hX2v)) (flagCMul_mem V2 v hXv)
  have hg := V2.add_mem (V2.add_mem hQ (flagCMul_mem V2 s hX2v)) (flagCMul_mem V2 z hXv)
  apply flagUseProduct hf hg (n:=4)
  intro V3 h23 hprod
  have hQ3 := h23 hQ
  have hX3 := h23 hXv
  have hX23 := h23 hX2v
  have h13 := h23 h1v
  have hR3 : flagRPhys w∈V3 := by
    have hh := V3.sub_mem (V3.sub_mem hprod (flagCMul_mem V3 (u*s+w 0*(v+z)) hQ3))
      (flagCMul_mem V3 (v*z) hX23)
    have he : (flagQPhys w+C u*X^2+C v*X)*(flagQPhys w+C s*X^2+C z*X) -
        C (u*s+w 0*(v+z))*flagQPhys w-C (v*z)*X^2 = flagRPhys w := by rw [hR]; ring
    exact he ▸ hh
  have hT3 : ∀ p∈flagTPhys w,p∈V3 := by
    intro p hp
    simp only [flagTPhys,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have hU3 : ∀ p∈([X,X^2,flagQPhys w]:List ℝ[X]),p∈V3 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have hV3 : ∀ p∈([X,X^2]:List ℝ[X]),p∈V3 := by
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  apply flagUseProduct (V3.add_mem hR3 (flagPolyLin_mem V3 _ _ hU3))
    (V3.add_mem hQ3 (flagPolyLin_mem V3 _ _ hV3)) (n:=3)
  intro V4 h34 hHprod
  have hH4 : flagHPhys w∈V4 := hHprod
  have hT4 : ∀ p∈flagTPhys w,p∈V4 := fun p hp=>h34 (hT3 p hp)
  apply flagUseProduct (V4.add_mem hH4 (flagPolyLin_mem V4 [w 9,w 10,w 11,w 12] _ hT4))
    (V4.add_mem hH4 (flagPolyLin_mem V4 [w 13,w 14,w 15,w 16] _ hT4)) (n:=2)
  intro V5 h45 hB1prod
  have hB15 : flagB1Phys w∈V5 := hB1prod
  have hH5 := h45 hH4
  have hT5 : ∀ p∈flagTPhys w,p∈V5 := fun p hp=>h45 (hT4 p hp)
  apply flagUseProduct (V5.add_mem hH5 (flagPolyLin_mem V5 [w 17,w 18,w 19,w 20] _ hT5))
    (V5.add_mem hH5 (flagPolyLin_mem V5 [w 21,w 22,w 23,w 24] _ hT5)) (n:=1)
  intro V6 h56 hB2prod
  have hB16 := h56 hB15
  have hB26 : flagB2Phys w∈V6 := hB2prod
  have hD6 : flagDPhys w∈V6 := V6.sub_mem hB26 hB16
  have hW6 : ∀ p∈flagWPhys w,p∈V6 := by
    intro p hp
    simp only [flagWPhys,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h56 (h45 (h34 h13))
    · exact h56 (h45 (h34 hX3))
    · exact h56 (h45 (h34 hX23))
    · exact h56 (h45 (h34 hQ3))
    · exact h56 (h45 (h34 hR3))
    · exact h56 (h45 hH4)
  have hF6 : flagFPhys w∈V6 := V6.add_mem (V6.add_mem hB16 (flagCMul_mem V6 (w 25) hD6))
    (flagPolyLin_mem V6 _ _ hW6)
  have hG6 : flagGPhys w∈V6 := V6.add_mem hD6 (flagPolyLin_mem V6 _ _ hW6)
  apply flagUseProduct hF6 hG6 (n:=0)
  intro V7 h67 hFG
  apply Computes.finish
  exact V7.add_mem (flagCMul_mem V7 (w 26) hFG) (flagPolyLin_mem V7 _ _ (fun p hp=>h67 (hW6 p hp)))

#print axioms flag44Parts_eq_physical
#print axioms flag44_coordinate_physical
#print axioms flagR_realization
#print axioms flagYPhys_computes
end
end MF25.SevenFlag
