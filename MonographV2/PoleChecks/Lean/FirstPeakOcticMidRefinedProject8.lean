import FirstPeakOcticMidCoordinates
import FirstPeakOcticMidRefined5
import FirstPeakOcticMidRefined7
import FirstPeakOcticMidRefined8

/-! Integer representatives of the refined equations in the projective variables. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Refined
variable {R K : Type} [CommRing R] [Field K]

def row11 (w : Point R) :=
    36*w.f*w.g

def row12 (w : Point R) :=
    54*w.f*w.u-54*w.s*w.x-54*w.L^2*w.Q-54*w.L*w.Q*w.x+18*w.P*w.g^2-18*w.Q*w.x^2

def row13 (w : Point R) :=
    54*w.g*w.u-54*w.r*w.x

def row3 (w : Point R) :=
    -36*w.L*w.Q*w.g-18*w.Q*w.g*w.x

def row4 (w : Point R) :=
    -18*w.v-36*w.f*w.g*w.t+108*w.r*w.s*w.t^2

def row5 (w : Point R) :=
    -54*w.f+108*w.s

def row7 (w : Point R) :=
    27*w.v+54*w.L*w.n+54*w.Q*w.b-324*w.a*w.g-216*w.a*w.r-36*w.f*w.g-108*w.f*w.r*w.t-108*w.g*w.s*w.t+36*w.L*w.Q*w.g*w.t

def row8 (w : Point R) :=
    -432*w.a-108*w.f-162*w.s*w.t+54*w.L*w.Q*w.t

def eval (w : Point R) : ℕ → R
  | 11 => row11 w
  | 12 => row12 w
  | 13 => row13 w
  | 3 => row3 w
  | 4 => row4 w
  | 5 => row5 w
  | 7 => row7 w
  | 8 => row8 w
  | _ => 0

theorem eval_map (φ : R →+* K) (w : Point R) (i : Fin 14) :
    φ (eval w i.val)=eval (move φ w) i.val := by
  fin_cases i <;> simp [map_ofNat,eval,move,row11,row12,row13,row3,row4,row5,row7,row8]

#print axioms eval_map
end Refined

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Project the original sparse equations to the refined chart. Every factor outside the valuation ring is cancelled before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Refined
variable {K : Type} [Field K] [CharZero K] {d : Gauge K} {x : ℕ → K}

theorem project11 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 11*((top11).read x+removed x 11))=eval (bend (point d x) d.m δ) 11 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top11,Expr.read_mul,num_read,letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide)]
  norm_num [removed,eval,row11,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

theorem project12 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 12*((top12).read x+removed x 12))=eval (bend (point d x) d.m δ) 12 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top12,Expr.read_mul,num_read,Expr.read_add,letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 5 (by decide) (by decide),letter_read x 7 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide)]
  norm_num [removed,eval,row12,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

theorem project13 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 13*((top13).read x+removed x 13))=eval (bend (point d x) d.m δ) 13 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top13,Expr.read_mul,num_read,Expr.read_add,letter_read x 4 (by decide) (by decide),letter_read x 5 (by decide) (by decide),letter_read x 7 (by decide) (by decide),letter_read x 10 (by decide) (by decide)]
  norm_num [removed,eval,row13,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

theorem project3 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 3*((top3).read x+removed x 3))=eval (bend (point d x) d.m δ) 3 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top3,Expr.read_mul,num_read,Expr.read_add,letter_read x 4 (by decide) (by decide),letter_read x 5 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide)]
  norm_num [removed,eval,row3,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

theorem project4 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 4*((top4).read x+removed x 4))=eval (bend (point d x) d.m δ) 4 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top4,Expr.read_mul,num_read,Expr.read_add,letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 42 (by decide) (by decide)]
  norm_num [removed,eval,row4,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

theorem project5 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 5*((top5).read x+removed x 5))=eval (bend (point d x) d.m δ) 5 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top5,Expr.read_mul,num_read,Expr.read_add,letter_read x 3 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide)]
  norm_num [removed,eval,row5,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

#print axioms project11
#print axioms project12
#print axioms project13
#print axioms project3
#print axioms project4
#print axioms project5
end Refined

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Project the original sparse equations to the refined chart. Every factor outside the valuation ring is cancelled before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Refined
variable {K : Type} [Field K] [CharZero K] {d : Gauge K} {x : ℕ → K}

theorem project7 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 7*((top7).read x+removed x 7))=eval (bend (point d x) d.m δ) 7 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top7,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 13 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide),letter_read x 42 (by decide) (by decide)]
  norm_num [removed,eval,row7,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

theorem project8 (g : d.Valid x) {δ : K} (r : δ≠0) (q : d.q=1) :
    54*(refineMass d δ 8*((top8).read x+removed x 8))=eval (bend (point d x) d.m δ) 8 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top8,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide)]
  norm_num [removed,eval,row8,point,mass,forceQ,ht,hc,bend,refineMass,q]
  all_goals field_simp <;> ring

#print axioms project7
#print axioms project8
end Refined

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
