import BReflection.NinthRowsData
import BReflection.WeightedOriginalResidue
open Polynomial
namespace MultiplicationBudget.BReflection.Ninth
open IsLocalRing
noncomputable section
set_option maxHeartbeats 2000000

def xsElim {R : Type*} [CommRing R] (h d f v x s : R) : R :=
  let D:=30*(2*d+x)
  let A1:= -180*d^2-180*d*x+v^2-60*x^2
  let B1:=6*d^2+15*d*x+5*x^2
  let A3:=1140*d^2-120*d*v+900*d*x+3*v^2-60*v*x+300*x^2
  let B3:= -102*d^2+6*d*v-75*d*x+4*v*x-25*x^2
  h*(D*A3-(3*D-20*v)*A1)+f*(D*B3-(3*D-20*v)*B1)+3*(8*D-20*v)*x*s

def vsElim {R : Type*} [CommRing R] (d v x u : R) : R :=
  v*(240*d^2-120*d*v+8*v^2-60*v*x-60*u)+30*(2*d+x)*(-72*d^2+6*d*v+4*v*x+24*u)

theorem xsElim_actual {K : Type} [Field K] [CharZero K] (w : Scaled K)
    (h0 : nrow0 w=0) (h1 : nrow1 w=0) (h3 : nrow3 w=0) : xsElim w.h w.d w.f w.v w.x w.s=0 := by
  unfold xsElim
  unfold nrow0 at h0
  unfold nrow1 at h1
  unfold nrow3 at h3
  linear_combination 90*(2*w.d+w.x)*h3-3*(90*(2*w.d+w.x)-20*w.v)*h1-90*w.u*h0

theorem vsElim_actual {K : Type} [Field K] [CharZero K] (w : Scaled K)
    (hn : w.h≠0) (h0 : nrow0 w=0) (h1 : nrow1 w=0) (h3 : nrow3 w=0) : vsElim w.d w.v w.x w.u=0 := by
  have he : w.h*vsElim w.d w.v w.x w.u=0 := by
    unfold vsElim
    unfold nrow0 at h0
    unfold nrow1 at h1
    unfold nrow3 at h3
    linear_combination 3*w.v*(h3+5*h1)-(3/2)*( -72*w.d^2+6*w.d*w.v+4*w.v*w.x+24*w.u)*h0
  exact (mul_eq_zero.mp he).resolve_left hn

theorem xsElim_scale {K : Type} [Field K] (δ h d f v x s : K) : xsElim (δ*h) d (δ*f) v x (δ*s)=δ*xsElim h d f v x s := by unfold xsElim;ring

theorem xs10_actual_exclude {K : Type} {Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Scaled K) (z : Scaled V.valuationSubring) (δ : K) (hδ : δ≠0)
    (hh : w.h=δ*(z.h:K)) (hf : w.f=δ*(z.f:K)) (hs : w.s=δ*(z.s:K))
    (hd : w.d=(z.d:K)) (hv : w.v=(z.v:K)) (hx : w.x=(z.x:K))
    (h0 : nrow0 w=0) (h1 : nrow1 w=0) (h3 : nrow3 w=0)
    (rh : residue _ z.h=0) (rf : residue _ z.f=0) (rd : residue _ z.d=0)
    (rv : residue _ z.v=0) (rx : residue _ z.x=1) (rs : residue _ z.s=1) : False := by
  have he := xsElim_actual w h0 h1 h3
  rw [hh,hd,hf,hv,hx,hs,xsElim_scale] at he
  have h' := (mul_eq_zero.mp he).resolve_left hδ
  have hz : xsElim z.h z.d z.f z.v z.x z.s=0 := by
    apply V.valuationSubring.subtype_injective
    simpa only [xsElim,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,ValuationSubring.subtype_apply] using h'
  have hm:=congrArg (residue V.valuationSubring) hz
  simp only [xsElim,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,rh,rf,rd,rv,rx,rs] at hm
  have hbad : (720:ResidueField V.valuationSubring)=0 := by convert hm using 1; ring
  exact (by decide : ¬(31:ℕ)∣720) ((CharP.cast_eq_zero_iff (ResidueField V.valuationSubring) 31 720).mp hbad)

theorem vs00_actual_exclude {K : Type} {Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Scaled K) (z : Scaled V.valuationSubring) (hn : w.h≠0)
    (hd : w.d=(z.d:K)) (hv : w.v=(z.v:K)) (hx : w.x=(z.x:K)) (hu : w.u=(z.u:K))
    (h0 : nrow0 w=0) (h1 : nrow1 w=0) (h3 : nrow3 w=0)
    (rd : residue _ z.d=0) (rv : residue _ z.v=1) (rx : residue _ z.x=0) (ru : residue _ z.u=0) : False := by
  have he:=vsElim_actual w hn h0 h1 h3
  rw [hd,hv,hx,hu] at he
  have hz : vsElim z.d z.v z.x z.u=0 := by
    apply V.valuationSubring.subtype_injective
    simpa only [vsElim,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,ValuationSubring.subtype_apply] using he
  have hm:=congrArg (residue V.valuationSubring) hz
  simp only [vsElim,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,rd,rv,rx,ru] at hm
  have hbad : (8:ResidueField V.valuationSubring)=0 := by convert hm using 1; ring
  exact (by decide : ¬(31:ℕ)∣8) ((CharP.cast_eq_zero_iff (ResidueField V.valuationSubring) 31 8).mp hbad)
#print axioms xsElim_actual
#print axioms vsElim_actual
#print axioms xs10_actual_exclude
#print axioms vs00_actual_exclude
end
end MultiplicationBudget.BReflection.Ninth
