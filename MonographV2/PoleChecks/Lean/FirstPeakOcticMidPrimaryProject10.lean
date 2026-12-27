import FirstPeakOcticMidCoordinates
import FirstPeakOcticMidPrimary5
import FirstPeakOcticMidPrimary6
import FirstPeakOcticMidPrimary7
import FirstPeakOcticMidPrimary8
import FirstPeakOcticMidPrimary9
import FirstPeakOcticMidPrimary10

/-! Integer representatives of the primary equations in the projective variables. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Primary
variable {R K : Type} [CommRing R] [Field K]

def row0 (w : Point R) :=
    -9*w.v^2-54*w.Q*w.b*w.v+36*w.f*w.g*w.n+4320*w.a*w.b*w.f*w.g-1080*w.L*w.a^3*w.v-1080*w.P*w.b^3*w.v

def row1 (w : Point R) :=
    -54*w.s*w.x+54*w.c*w.f*w.u+18*w.P*w.c*w.g^2-18*w.Q*w.c*w.x^2+90*w.c*w.f*w.x^2-432*w.a*w.c*w.x^3-1080*w.P*w.b^2*w.c*w.x^2

def row2 (w : Point R) :=
    -54*w.r*w.x+54*w.c*w.g*w.u+18*w.L*w.c*w.f^2+90*w.c*w.g*w.x^2-432*w.b*w.c*w.x^3-1080*w.L*w.a^2*w.c*w.x^2

def row4 (w : Point R) :=
    -18*w.c*w.v-36*w.c*w.f*w.g*w.t+108*w.r*w.s*w.t^2-2*w.L*w.c^2*w.f^3*w.t^2-2*w.P*w.c^2*w.g^3*w.t^2

def row5 (w : Point R) :=
    -54*w.f+108*w.s-18*w.P*w.c*w.g^2*w.t+54*w.P*w.r^2*w.t^2

def row6 (w : Point R) :=
    -54*w.g+108*w.r-18*w.L*w.c*w.f^2*w.t+54*w.L*w.s^2*w.t^2

def row7 (w : Point R) :=
    27*w.v+54*w.Q*w.b-324*w.a*w.g-216*w.a*w.r-324*w.b*w.f-216*w.b*w.s-36*w.c*w.f*w.g-108*w.f*w.r*w.t-108*w.g*w.s*w.t+1080*w.L*w.a^3+1080*w.P*w.b^3-108*w.L*w.a*w.c*w.f^2*w.t-108*w.L*w.a*w.s^2*w.t^2-108*w.P*w.b*w.c*w.g^2*w.t-108*w.P*w.b*w.r^2*w.t^2-18*w.L*w.c*w.f^2*w.s*w.t^2-18*w.P*w.c*w.g^2*w.r*w.t^2

def row8 (w : Point R) :=
    -432*w.a-108*w.c*w.f-162*w.s*w.t-324*w.P*w.b*w.c*w.g*w.t-216*w.P*w.b*w.c*w.r*w.t-18*w.P*w.c^2*w.g^2*w.t-108*w.P*w.c*w.g*w.r*w.t^2

def row9 (w : Point R) :=
    -432*w.b-108*w.c*w.g-162*w.r*w.t-324*w.L*w.a*w.c*w.f*w.t-216*w.L*w.a*w.c*w.s*w.t-18*w.L*w.c^2*w.f^2*w.t-108*w.L*w.c*w.f*w.s*w.t^2

def row10 (w : Point R) :=
    18*w.n-432*w.a*w.b+36*w.c*w.v+108*w.Q*w.b*w.c-324*w.a*w.c*w.g-486*w.a*w.r*w.t-324*w.b*w.c*w.f-486*w.b*w.s*w.t+36*w.Q*w.c*w.r*w.t-54*w.Z*w.c*w.g*w.t+108*w.Z*w.c*w.r*w.t-72*w.c*w.f*w.r*w.t-72*w.c*w.g*w.s*w.t-216*w.r*w.s*w.t^2+2160*w.L*w.a^3*w.c+2160*w.P*w.b^3*w.c-486*w.L*w.a^2*w.c*w.f*w.t+540*w.L*w.a^2*w.c*w.s*w.t-486*w.P*w.b^2*w.c*w.g*w.t+540*w.P*w.b^2*w.c*w.r*w.t-54*w.L*w.a*w.c^2*w.f^2*w.t-324*w.L*w.a*w.c*w.f*w.s*w.t^2-54*w.P*w.b*w.c^2*w.g^2*w.t-324*w.P*w.b*w.c*w.g*w.r*w.t^2-36*w.L*w.c*w.f*w.s^2*w.t^3-36*w.P*w.c*w.g*w.r^2*w.t^3

def eval (w : Point R) : ℕ → R
  | 0 => row0 w
  | 1 => row1 w
  | 2 => row2 w
  | 4 => row4 w
  | 5 => row5 w
  | 6 => row6 w
  | 7 => row7 w
  | 8 => row8 w
  | 9 => row9 w
  | 10 => row10 w
  | _ => 0

theorem eval_map (φ : R →+* K) (w : Point R) (i : Fin 14) :
    φ (eval w i.val)=eval (move φ w) i.val := by
  fin_cases i <;> simp [map_ofNat,eval,move,row0,row1,row2,row4,row5,row6,row7,row8,row9,row10]

#print axioms eval_map
end Primary

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Project the original sparse equations to the primary chart. Every factor outside the valuation ring is cancelled before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Primary
variable {K : Type} [Field K] [CharZero K] {d : Gauge K} {x : ℕ → K}

theorem project0 (g : d.Valid x) :
    54*(mass d 0*((top0).read x+removed x 0))=eval (point d x) 0 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top0,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 12 (by decide) (by decide),letter_read x 13 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide),letter_read x 42 (by decide) (by decide)]
  norm_num [removed,eval,row0,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project1 (g : d.Valid x) :
    54*(mass d 1*((top1).read x+removed x 1))=eval (point d x) 1 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top1,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 5 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide)]
  norm_num [removed,eval,row1,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project2 (g : d.Valid x) :
    54*(mass d 2*((top2).read x+removed x 2))=eval (point d x) 2 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top2,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 5 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 12 (by decide) (by decide)]
  norm_num [removed,eval,row2,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project4 (g : d.Valid x) :
    54*(mass d 4*((top4).read x+removed x 4))=eval (point d x) 4 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top4,Expr.read_mul,num_read,Expr.read_add,letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 12 (by decide) (by decide),letter_read x 42 (by decide) (by decide)]
  norm_num [removed,eval,row4,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project5 (g : d.Valid x) :
    54*(mass d 5*((top5).read x+removed x 5))=eval (point d x) 5 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top5,Expr.read_mul,num_read,Expr.read_add,letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide)]
  norm_num [removed,eval,row5,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project6 (g : d.Valid x) :
    54*(mass d 6*((top6).read x+removed x 6))=eval (point d x) 6 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top6,Expr.read_mul,num_read,Expr.read_add,letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 12 (by decide) (by decide)]
  norm_num [removed,eval,row6,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

#print axioms project0
#print axioms project1
#print axioms project2
#print axioms project4
#print axioms project5
#print axioms project6
end Primary

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Project the original sparse equations to the primary chart. Every factor outside the valuation ring is cancelled before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Primary
variable {K : Type} [Field K] [CharZero K] {d : Gauge K} {x : ℕ → K}

theorem project7 (g : d.Valid x) :
    54*(mass d 7*((top7).read x+removed x 7))=eval (point d x) 7 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top7,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 12 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide),letter_read x 42 (by decide) (by decide)]
  norm_num [removed,eval,row7,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project8 (g : d.Valid x) :
    54*(mass d 8*((top8).read x+removed x 8))=eval (point d x) 8 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top8,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide)]
  norm_num [removed,eval,row8,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

theorem project9 (g : d.Valid x) :
    54*(mass d 9*((top9).read x+removed x 9))=eval (point d x) 9 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top9,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 12 (by decide) (by decide)]
  norm_num [removed,eval,row9,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

#print axioms project7
#print axioms project8
#print axioms project9
end Primary

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Project the original sparse equations to the primary chart. Every factor outside the valuation ring is cancelled before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

open Residual.Paired
namespace Primary
variable {K : Type} [Field K] [CharZero K] {d : Gauge K} {x : ℕ → K}

theorem project10 (g : d.Valid x) :
    54*(mass d 10*((top10).read x+removed x 10))=eval (point d x) 10 := by
  obtain ⟨hm,hp,hq,ha,hb,ht,hc⟩ := g
  simp only [top10,Expr.read_mul,num_read,Expr.read_add,letter_read x 1 (by decide) (by decide),letter_read x 2 (by decide) (by decide),letter_read x 3 (by decide) (by decide),letter_read x 4 (by decide) (by decide),letter_read x 6 (by decide) (by decide),letter_read x 8 (by decide) (by decide),letter_read x 9 (by decide) (by decide),letter_read x 10 (by decide) (by decide),letter_read x 11 (by decide) (by decide),letter_read x 12 (by decide) (by decide),letter_read x 13 (by decide) (by decide),letter_read x 14 (by decide) (by decide),letter_read x 16 (by decide) (by decide),letter_read x 42 (by decide) (by decide)]
  norm_num [removed,eval,row10,point,mass,forceQ,ht,hc]
  all_goals field_simp <;> ring

#print axioms project10
end Primary

end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
