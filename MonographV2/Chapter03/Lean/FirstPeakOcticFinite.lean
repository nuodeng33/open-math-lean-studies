import FirstPeakOcticDeficit
import FirstPeakTieSpecialize
import FirstPeakDiscriminant

/-! At an octic unit neither independent low shift can dominate the quartic displacement. The obstruction uses all odd input slots and is geometric. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Quartic
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}

theorem shifts_bound (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (d : w.d=1) (f : A.valuation w.f<1) :
    size A.valuation w.s w.r≤max 1 (A.valuation w.t) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let T := sectionT Y w
  let W := wOf Y T
  let L := lOf Y T
  by_contra! big
  obtain ⟨hs,_,_,_,wl⟩ := larger m h hc big
  have gh : v w.g<v o ∧ v (Constant.J Y w-entry Y w)<v o := by
    rcases le_or_gt (v w.t) 1 with t|t
    · rw [max_eq_left t] at big
      exact (larger_bounded m h hc t big).2
    rw [max_eq_right t.le] at big
    exact (fast_direction m h hc t big).2
  obtain ⟨g,j⟩ := gh
  obtain ⟨eq,p',_⟩ := pivot m h hc
  have p0 := (p' a).1
  have l3 : v (L.coeff 3)<v o := by
    have e1 : v (W.coeff 2*w.g)<v o := by
      rw [map_mul];exact (mul_le_of_le_one_left zero_le ((graded m h hc).w 2).1).trans_lt g
    have e2 : v (W.coeff 1*w.f)<v o := by
      rw [map_mul];exact (mul_le_of_le_one_right zero_le h.f).trans_lt wl
    rw [show L.coeff 3=Constant.J Y w-entry Y w+entry Y w+W.coeff 1*w.f+W.coeff 2*w.g by
      change L.coeff 3=L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f-entry Y w+entry Y w+
        W.coeff 1*w.f+W.coeff 2*w.g
      ring]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt j p0) e2) e1
  have hn := v.pos_iff.mpr m.nz
  obtain ⟨yl,b0,_⟩ := sizes m
  have rel : red A (Y.coeff 29/o)=3*red A (w.b/o) := by
    have t := (triple (reads.of_le b0)).sub (reads.of_le yl)
    rw [show 3*(w.b/o)-Y.coeff 29/o=W.coeff 1/o by
      rw [show W.coeff 1=3*w.b-Y.coeff 29 from (actual_second_H_constant h.center w).2.2.2.1]
      ring] at t
    have z : v (W.coeff 1/o)<1 := by rw [map_div₀,div_lt_one₀ hn];exact wl
    exact (sub_eq_zero.mp (t.2.symm.trans (reads.of_lt z).2)).symm
  obtain ⟨p7,t⟩ := probe m h hc a d f g rel
  have seven := (red_vanish p7.1).mp p7.2
  rw [map_div₀,div_lt_one₀ hn] at seven
  have e := fifth_zero m h hc hs f g p0 seven l3
  have b : red A (w.b/o)=0 := by linear_combination (t.2.symm.trans e)/5
  rw [b,mul_zero] at rel
  have be := (red_vanish b0).mp b
  have ye := (red_vanish yl).mp rel
  rw [map_div₀,div_lt_one₀ hn] at be ye
  exact eq.le.not_gt (max_lt ye (max_lt be g))

theorem at_octic {x : AffineB.Fiber (target K dst₁)} {ρ : K}
    (hc : CenteredAtZero A.valuation) (h : Passage A.valuation x ρ)
    (a : A.valuation (inputAt x ρ).a<1)
    (b : A.valuation (inputAt x ρ).b<1)
    (d : (inputAt x ρ).d=1)
    (f : A.valuation (inputAt x ρ).f<1)
    (g : A.valuation (inputAt x ρ).g<1) :
    let w := inputAt x ρ
    A.valuation w.s≤max 1 (A.valuation w.t) ∧ A.valuation w.r≤max 1 (A.valuation w.t) := by
  obtain ⟨_,m⟩ := Tenth.choose h hc b g
  exact max_le_iff.mp (shifts_bound m (h.model hc) hc a d f)

#print axioms shifts_bound
#print axioms at_octic
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The quartic image belongs to the original residue field since the eighth coefficient itself is normalized to one. The two low rows would otherwise produce a square root of thirty. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Source.Calc RatJet
theorem no30 (q : FirstPlaces) (hf : Odd (firstInertia q)) (d : peakK q) :
    d^2≠30 := by
  intro e
  obtain ⟨hy,odd⟩ := odd_labels q hf
  let sys : Unit → MvPolynomial Unit ℚ := fun _ => MvPolynomial.X ()^2-30
  let x : Unit → peakK q := fun _ => d
  have hx : ∀ j, MvPolynomial.aeval x (sys j)=0 := by
    intro j
    simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,x]
    linear_combination e
  obtain ⟨p,hp,hd,z,hz,_⟩ := specialize_independent_labels (peakY q) hy odd sys
    (fun _ : Empty => 0) x hx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos hd.pos
  have r := hz ()
  simp only [sys,map_sub,map_pow,map_ofNat,MvPolynomial.aeval_X,sub_eq_zero] at r
  have s : IsSquare (algebraMap ℚ (AdjoinRoot p) (30:ℚ)) := by
    refine ⟨z (),?_⟩
    rw [map_ofNat,←sq,r]
  have n := square_descends_odd_extension ℚ (AdjoinRoot p) hd _ s
  have m : IsSquare (30:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_ofNat] using n)
  obtain ⟨u,hu⟩ := m
  rcases (show u≤5 ∨ 6≤u by omega) with lo|hi
  · have k := Nat.mul_le_mul lo lo
    omega
  have k := Nat.mul_le_mul hi hi
  omega


def row10 := num (7/3)*Small.u 0*Small.u 0*Small.u 0*Small.u 0*Small.u 1+
    num (-5/27)*Small.u 0*Small.u 1*Small.u 1*Small.u 1+
    num (-2)*Small.u 0*Small.u 0*Small.u 1*Small.u 2+
    num (-1)*Small.u 1*Small.u 2*Small.u 2+
    num (4)*Small.u 0*Small.u 0*Small.u 0*Small.u 4+
    num (-1/3)*Small.u 1*Small.u 1*Small.u 4+
    num (2)*Small.u 3*Small.u 4+
    num (1)*Small.u 5*Small.u 5+
    num (-1/3)*Small.u 0*Small.u 0*Small.u 6*Small.u 6+
    num (-1/3)*Small.u 2*Small.u 6*Small.u 6
def row6 := num (-2/3)*Small.u 0*Small.u 0*Small.u 0*Small.u 0*Small.u 0*Small.u 1+
    num (-2/9)*Small.u 0*Small.u 0*Small.u 1*Small.u 1*Small.u 1+
    num (-8/3)*Small.u 0*Small.u 0*Small.u 0*Small.u 1*Small.u 2+
    num (4/27)*Small.u 1*Small.u 1*Small.u 1*Small.u 2+
    num (-6)*Small.u 0*Small.u 1*Small.u 2*Small.u 2+
    num (-2)*Small.u 0*Small.u 0*Small.u 1*Small.u 3+
    num (-2)*Small.u 1*Small.u 2*Small.u 3+
    num (-1)*Small.u 0*Small.u 0*Small.u 0*Small.u 0*Small.u 4+
    num (-1)*Small.u 0*Small.u 1*Small.u 1*Small.u 4+
    num (-6)*Small.u 0*Small.u 0*Small.u 2*Small.u 4+
    num (-3)*Small.u 2*Small.u 2*Small.u 4+
    num (-4)*Small.u 0*Small.u 3*Small.u 4+
    num (-1)*Small.u 1*Small.u 4*Small.u 4+
    num (-2)*Small.u 0*Small.u 5*Small.u 5+
    num (-2)*Small.u 0*Small.u 0*Small.u 5*Small.u 6+
    num (-2)*Small.u 2*Small.u 5*Small.u 6+
    num (-4/9)*Small.u 0*Small.u 0*Small.u 0*Small.u 6*Small.u 6+
    num (2/27)*Small.u 1*Small.u 1*Small.u 6*Small.u 6+
    num (-2)*Small.u 0*Small.u 2*Small.u 6*Small.u 6+
    num (-1/3)*Small.u 3*Small.u 6*Small.u 6

theorem finite {K : Type} [Field K] [CharZero K] (w : RowInput K)
    (h : Small.Rest w) (a : w.a=0) (b : w.b=0) (d : w.d=1)
    (f : w.f=0) (g : w.g=0) (x : w.x=0) (u : w.u=0)
    (n : (3*w.t+3)^2≠30) :
    w.s=0 ∧ w.r=0 := by
  let y := Small.word w
  have yh : Small.Rest (Small.data y) := by rw [Small.recorded w a b x u];exact h
  have hz : y 0^(0+1)=0 := by change (0:K)^(0+1)=0;simp
  obtain ⟨_,t,_,_,r,_⟩ := Small.row_values y hz yh
  have t0 : row10.read y=0 :=
    (Expr.eq_of_agrees y hz (by decide +kernel :
      Expr.agrees 0 row10 (.lit Small.low10)=true)).trans t
  have r0 : row6.read y=0 :=
    (Expr.eq_of_agrees y hz (by decide +kernel :
      Expr.agrees 0 row6 (.lit Small.low6)=true)).trans r
  have e (i : ℕ) (hi : i<42) : (Small.u i).read y=Small.word w (i+1) := Small.var_read _ hi
  simp only [row10,row6,Expr.read_mul,Expr.read_add,num_read,e 0 (by decide),
    e 1 (by decide),
    e 2 (by decide),
    e 3 (by decide),
    e 4 (by decide),
    e 5 (by decide),
    e 6 (by decide)] at t0 r0
  norm_num [Small.word,d,f,g] at t0 r0
  have s : w.s=0 := (mul_eq_zero.mp (show ((3*w.t+3)^2-30)*w.s=0 by
      linear_combination -3*(2*t0+r0))).resolve_left (sub_ne_zero.mpr n)
  rw [s] at t0
  exact ⟨s,sq_eq_zero_iff.mp (by linear_combination t0)⟩

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem descend (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (hd : (inputAt (original K σ) ρ).d=1)
    (ht : A.valuation (inputAt (original K σ) ρ).t≤1) :
    (3*red A (inputAt (original K σ) ρ).t+3)^2≠30 := by
  let z := coordinate 6/(coordinate 2)^2
  have d : ρ^4*σ (coordinate 2)=1 := (source_grade σ ρ 2).symm.trans hd
  have a : (inputAt (original K σ) ρ).t=ρ^8*σ (coordinate 6) := source_grade σ ρ 6
  have e : σ z=(inputAt (original K σ) ρ).t := by
    unfold z
    rw [map_div₀,map_pow,a,div_eq_mul_inv,←inv_pow,inv_eq_of_mul_eq_one_left d]
    ring
  obtain ⟨u,hu⟩ := captures hs z (e.symm ▸ ht)
  rw [e] at hu
  intro eq
  apply no30 q hf (3*u+3)
  apply (restrictResidue hs).injective
  rw [map_pow,map_add,map_mul,hu,map_ofNat,map_ofNat]
  exact eq

theorem short (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (ho : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
    (a : A.valuation (inputAt (original K σ) ρ).a<1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (d : (inputAt (original K σ) ρ).d=1)
    (f : A.valuation (inputAt (original K σ) ρ).f<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1) :
    let w := inputAt (original K σ) ρ
    A.valuation w.s<1 ∧ A.valuation w.r<1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  intro w
  obtain ⟨s,r⟩ := at_octic hc h a b d f g
  rw [max_eq_left t] at s r
  have m := h.model hc
  rcases le_or_gt (A.valuation w.c) 1 with c|c
  · have e := m.low_specialization hc a b t c s r
    have pair := finite _ e (reads.of_lt a).2 (reads.of_lt b).2
      (show red A w.d=1 by rw [show w.d=1 from d,red_one])
      (reads.of_lt f).2 (reads.of_lt g).2 rfl rfl (descend hs ho d t)
    exact ⟨(red_vanish s).mp pair.1,(red_vanish r).mp pair.2⟩
  obtain ⟨s0,r0,_⟩ := Tie.specialize m hc t s r c
  exact ⟨s0,r0⟩

#print axioms no30
#print axioms finite
#print axioms descend
#print axioms short
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
