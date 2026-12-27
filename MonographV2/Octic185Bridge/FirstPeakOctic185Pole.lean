import FirstPeakOctic185Rows
import BReflection.WeightedOriginalResidue

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185
open MultiplicationBudget.BReflection.TransferWide
open MultiplicationBudget.BReflection.TransferWide.Reduction
noncomputable section
set_option maxRecDepth 90000
set_option maxHeartbeats 14000000

open IsLocalRing

theorem lift_inverse {A K : Type} [CommRing A] [IsLocalRing A] [Field K]
    [CharP (ResidueField A) 10007] (i : A →+* K) (d : ℕ) (nd : ¬10007 ∣ d) :
    ∃ y : A, i y=(d:K)⁻¹ ∧ residue A y=(d:ResidueField A)⁻¹ := by
  have hu : IsUnit (d:A) := by
    rw [←residue_ne_zero_iff_isUnit,map_natCast]
    exact fun h => nd ((CharP.cast_eq_zero_iff _ 10007 d).mp h)
  obtain ⟨y,eq⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨y,?_,?_⟩
  · have e := congrArg i eq
    rw [map_mul,map_natCast,map_one] at e
    exact (inv_eq_of_mul_eq_one_right e).symm
  have e := congrArg (residue A) eq
  rw [map_mul,map_natCast,map_one] at e
  exact (inv_eq_of_mul_eq_one_right e).symm

theorem reduce_matrix {A K : Type} [CommRing A] [IsLocalRing A] [Field K]
    [CharP (ResidueField A) 10007] (i : A →+* K) (inj : Function.Injective i)
    (x t c u a f s g r n m : A)
    (h : Matrix (i x) (i t) (i c) 1 (i u) (i a) (i f) (i s) 1 (i g) (i r) (i n) 0 (i m)) :
    Matrix (residue A x) (residue A t) (residue A c) 1 (residue A u)
      (residue A a) (residue A f) (residue A s) 1 (residue A g) (residue A r)
      (residue A n) 0 (residue A m) := by
  have rel (q : A) (e : i q=0) : residue A q=0 := by
    have z : q=0 := inj (e.trans (map_zero i).symm)
    rw [z,map_zero]
  obtain ⟨d2,a2,b2⟩ := lift_inverse i 2 (by decide)
  norm_num at a2 b2
  obtain ⟨d3,a3,b3⟩ := lift_inverse i 3 (by decide)
  norm_num at a3 b3
  obtain ⟨d6,a6,b6⟩ := lift_inverse i 6 (by decide)
  norm_num at a6 b6
  obtain ⟨d9,a9,b9⟩ := lift_inverse i 9 (by decide)
  norm_num at a9 b9
  obtain ⟨d27,a27,b27⟩ := lift_inverse i 27 (by decide)
  norm_num at a27 b27
  constructor
  · have k := rel (-120*a*1+2*f*g*d3-120*a*1*x-20*a*1*x^2-n-x*n-x^2*n*d6-40*1^3*0-20*1^3*x*0-2*1*m-1*x*m)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,a3,a6] using h.row0)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,b3,b6] using k
  · have k := rel (-40*a*1+2*f*1-60*a*x*1+5*f*x*1-40*a*x^2*1+5*f*x^2*1*d3-8*a*x^3*1+f*u-x*s*1-60*1^2*0*1+g^2*0*1*d3-60*1^2*x*0*1-20*1^2*x^2*0*1-m*1-x*m*1-x^2*m*1*d3)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,a3] using h.row1)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,b3] using k
  · have k := rel (-40*1*1+2*g*1-60*1*x*1+5*g*x*1-40*1*x^2*1+5*g*x^2*1*d3-8*1*x^3*1+g*u-x*r*1)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,a3] using h.row2)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,b3] using k
  · have k := rel (600*a*1*1-34*1*f*1-34*a*g*1+2*f*g*1+480*a*1*x*1-25*1*f*x*1-25*a*g*x*1+4*f*g*x*1*d3+200*a*1*x^2*1-25*1*f*x^2*1*d3-25*a*g*x^2*1*d3+40*a*1*x^3*1-120*a*1*u+3*1*f*u+3*a*g*u-60*a*1*x*u+5*1*x*s*1+5*a*x*r*1+5*n*1*d3-x*n*1-5*x^2*n*1*d3-x^3*n*1*d3-u*n-x*u*n*d2+380*1^3*0*1-40*1^2*g*0*1+1*g^2*0*1+300*1^3*x*0*1-20*1^2*g*x*0*1+100*1^3*x^2*0*1-20*1^3*u*0+9*1*m*1-2*g*m*1*d3+5*1*x*m*1-g*x*m*1*d3+5*1*x^2*m*1*d3-1*u*m)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_zero,a2,a3] using h.row3)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_zero,b2,b3] using k
  · have k := rel (-240*a*1+40*1*f*d3+40*a*g*d3-2*f*g*d3-80*a*1*x+120*a*1*t-2*f*g*t*d3-40*a*1*x*c+2*s*r-2*n*d3-2*x*n*d3+t*n-x*c*n*d3-200*1^3*0+20*1^2*g*0-g^3*0*d27+40*1^3*t*0-14*1*m*d3+g*m*d3+2*1*t*m)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,a3,a27] using h.row4)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,b3,b27] using k
  · have k := rel (-32*a+7*f*d3+40*a*t-2*f*t-f*t^2+4*s+2*c*s-120*1^2*0+40*1*g*0*d3-g^2*0*d3+60*1^2*t*0-g^2*t*0*d3+r^2*0-2*m*d3+t*m)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,a3] using h.row5)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,b3] using k
  · have k := rel (-32*1+7*g*d3+40*1*t-2*g*t-g*t^2+4*r+2*c*r)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,a3] using h.row6)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,b3] using k
  · have k := rel (-216*a*1+14*1*f+14*a*g-8*f*g*d9+20*a*1*x+28*1*f*t+28*a*g*t-4*f*g*t+120*a*1*x*t+120*a*1*t^2-6*1*f*t^2-6*a*g*t^2+60*a*1*x*t^2+120*a*1*c-2*f*g*c*d3+80*a*1*x*c+32*1*s-2*g*s-2*g*t*s-4*1*c*s+32*a*r-2*f*r-2*f*t*r-4*a*c*r-4*s*r+n*d3+x*n*d6+4*t*n*d3+x*t*n+t^2*n+x*t^2*n*d2+c*n+2*x*c*n*d3-300*1^3*0+14*1*g^2*0*d3-2*g^3*0*d9-80*1^3*t*0+40*1^2*g*t*0-2*1*g^2*t*0+20*1^3*t^2*0+40*1^3*c*0+60*1^2*r*0-g^2*r*0*d3-2*1*r^2*0-7*1*m+4*g*m*d9+2*g*t*m*d3+1*t^2*m+2*1*c*m+r*m)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,a2,a3,a6,a9] using h.row7)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_neg,map_zero,b2,b3,b6,b9] using k
  · have k := rel (12*a-2*f*d3+56*a*t-8*f*t*d3+36*a*t^2-6*f*t^2-8*a*t^3+40*a*c-2*f*c-2*f*t*c-s-6*t*s-3*t^2*s-4*c*s-108*1^2*0+14*1*g*0-4*g^2*0*d9+28*1*g*t*0-2*g^2*t*0+60*1^2*t^2*0-6*1*g*t^2*0+60*1^2*c*0-g^2*c*0*d3+32*1*r*0-2*g*r*0-2*g*t*r*0-4*1*c*r*0-2*r^2*0+m*d3+4*t*m*d3+t^2*m+c*m)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_zero,a3,a9] using h.row8)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_zero,b3,b9] using k
  · have k := rel (12*1-2*g*d3+56*1*t-8*g*t*d3+36*1*t^2-6*g*t^2-8*1*t^3+40*1*c-2*g*c-2*g*t*c-r-6*t*r-3*t^2*r-4*c*r)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,a3] using h.row9)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,b3] using k
  · have k := rel (512*a*1-42*1*f-42*a*g+10*f*g*d3-20*a*1*x-1984*a*1*t+112*1*f*t+112*a*g*t-6*f*g*t-280*a*1*x*t+696*a*1*t^2-18*1*f*t^2-18*a*g*t^2+180*a*1*x*t^2-8*a*1*t^3-600*a*1*c+34*1*f*c+34*a*g*c-2*f*g*c-120*a*1*x*c+240*a*1*t*c-6*1*f*t*c-6*a*g*t*c+80*a*1*x*t*c-59*1*s+14*g*s*d3+102*1*t*s-6*g*t*s-9*1*t^2*s+20*1*c*s-4*g*c*s*d3-59*a*r+14*f*r*d3+102*a*t*r-6*f*t*r-9*a*t^2*r+20*a*c*r-4*f*c*r*d3+6*s*r-4*t*s*r-n*d3-x*n*d6-10*t*n*d3-7*x*t*n*d3+4*t^2*n+3*x*t^2*n*d2+t^3*n*d3-5*c*n*d3-x*c*n+2*t*c*n+2*x*t*c*n*d3+1720*1^3*0-319*1^2*g*0+56*1*g^2*0*d3-g^3*0*d3-1960*1^3*t*0+222*1^2*g*t*0-6*1*g^2*t*0+240*1^3*t^2*0-9*1^2*g*t^2*0-380*1^3*c*0+40*1^2*g*c*0-1*g^2*c*0+40*1^3*t*c*0-280*1^2*r*0+34*1*g*r*0-g^2*r*0+120*1^2*t*r*0-6*1*g*t*r*0+10*1^2*c*r*0+10*1*r^2*0-2*g*r^2*0*d3+4*1*m-g*m*d3-28*1*t*m+2*g*t*m+6*1*t^2*m-9*1*c*m+2*g*c*m*d3+2*1*t*c*m-r*m*d3+2*t*r*m+2*c*r*m*d3)
      (by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_zero,a2,a3,a6] using h.row10)
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,div_eq_mul_inv,map_zero,b2,b3,b6] using k

/- A nonzero direction would give an integral representative with at least
one unit coordinate. The six base coordinates are left untouched. -/
theorem bounded_Q (done : Excluded) {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 10007]
    {x t c u a f s g r n m : K} (h : Matrix x t c 1 u a f s 1 g r n 0 m)
    (live : m≠0) (hx : V x≤1) (ht : V t≤1) (hc : V c≤1)
    (hu : V u≤1) (hg : V g≤1) (hr : V r≤1) : False := by
  let d : Fin 5 → K := ![a,f,s,n,m]
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => V (d i))
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 5)).Nonempty)
  have pos : 0<V (d j) := (V.pos_iff.mpr (show d 4≠0 from live)).trans_le (hmax 4 (Finset.mem_univ _))
  have bound (i : Fin 5) : V ((d j)⁻¹*d i)≤1 := by
    rw [map_mul,map_inv₀]
    exact (inv_mul_le_iff₀ pos).mpr ((hmax i (Finset.mem_univ _)).trans_eq (mul_one _).symm)
  let A := V.valuationSubring
  let y : Fin 5 → A := fun i => ⟨(d j)⁻¹*d i,bound i⟩
  have one : y j=1 := by
    apply A.subtype_injective
    rw [map_one]
    exact inv_mul_cancel₀ (V.pos_iff.mp pos)
  have scaled := h.scale_even (d j)⁻¹
  rw [mul_zero] at scaled
  have eq := reduce_matrix A.subtype A.subtype_injective
    ⟨x,hx⟩ ⟨t,ht⟩ ⟨c,hc⟩ ⟨u,hu⟩ (y 0) (y 1) (y 2) ⟨g,hg⟩ ⟨r,hr⟩ (y 3) (y 4) scaled
  obtain ⟨za,zf,zs,zn,zm⟩ := vanish done eq
  have zeros (i : Fin 5) : residue A (y i)=0 := by
    fin_cases i
    · exact za
    · exact zf
    · exact zs
    · exact zn
    · exact zm
  have zero := zeros j
  rw [one,map_one] at zero
  exact one_ne_zero zero

#print axioms lift_inverse
#print axioms reduce_matrix
#print axioms bounded_Q
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Q185
