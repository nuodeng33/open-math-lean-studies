import FirstPeakOcticJetReciprocalPolynomial
import FirstPeakOcticPairedReciprocal

/-! The explicit reciprocal polynomial is simultaneously a specialization of the original equations and of their integral fourth-order error. This holds for every nonzero reciprocal argument. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K]
    {y : K[X]} {w : RowInput K} {z : K}

def terms (q : Paired.Point K) : Fin 11 → K :=
  ![0,Paired.h1 q,h2 q,h3 q,h4 q,h5 q,h6 q,h7 q,h8 q,h9 q,h10 q]

def delta (y : K[X]) (w : RowInput K) (i : Fin 11) :=
  row y w i.val-terms (principal (bare y w)) i

omit [CharZero K] in
theorem placed (y : K[X]) (w : RowInput K) (J k z : K) :
    principal (bare (path y w J z) (vary w z k))=
      changeX (principal (bare y w)) z J k := by
  have l : Force.signal (path y w J z)=J*z-120*Force.evenHead y w*Force.oddHead y w := by
    rw [path,signal,Force.valueH]
    ring
  simp only [principal,changeX,bare,vary,l]
  simp only [Force.evenHead,Force.oddHead,path,
    unaltered _ _ (by decide : (30:ℕ)≠27),unaltered _ _ (by decide : (29:ℕ)≠27),
    unaltered _ _ (by decide : (28:ℕ)≠27),unaltered _ _ (by decide : (26:ℕ)≠27)]

theorem gap_value (hy : Centered y 32) (w : RowInput K) (J k : K)
    (nz : z≠0) (i : Fin 11) (hi : i≠0) :
    (gapPoly y w J k i).eval z =
      54*(if i.val<4 then z^3 else 1)*delta (path y w J z) (vary w z k) i := by
  have ex := read_expressed (w:=vary w z k) (center hy (J*z-Force.valueH y w))
    (show z*(vary w z k).x=1 from mul_inv_cancel₀ nz) (prescribed hy w J k nz)
    (show k=z^3*(vary w z k).u by change k=z^3*(k*z⁻¹^3);field_simp) i hi
  change expressed (path y w J z) w (J/3) z k i=
    (if i.val<4 then z^3 else 1)*row (path y w J z) (vary w z k) i.val at ex
  rw [eval_gap hy,ex,flux_read _ _ _ _ nz _ hi,delta,placed]
  simp only [terms,mul_sub,mul_assoc]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def size (a b : Γ) (i : Fin 11) :=
  if i=1 ∨ i=5 ∨ i=8 then a else if i=2 ∨ i=6 ∨ i=9 then b else a*b

theorem positive {a b : Γ} (ha : 0<a) (hb : 0<b) (i : Fin 11) : 0<size a b i := by
  rw [size]
  split
  · exact ha
  split
  · exact hb
  exact mul_pos ha hb

theorem small {A : ValuationSubring K} {a b : K} (h : Approx A y w a b)
    (i : Fin 11) (hi : i≠0) :
    A.valuation (delta y w i)<size (A.valuation a) (A.valuation b) i := by
  fin_cases i
  · exact False.elim (hi rfl)
  · exact h.e1
  · exact h.e2
  · exact h.e3
  · exact h.e4
  · exact h.e5
  · exact h.e6
  · exact h.e7
  · exact h.e8
  · exact h.e9
  · exact h.e10

#print axioms placed
#print axioms gap_value
#print axioms small
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Sampling transfers all ten errors from integral test values to a pole of the physical half-difference. The quotient coordinate is free on each bounded sample. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b J t k : K}
    (hc : CenteredAtZero A.valuation) (z : Basis A y w ρ a b)
    (hy : Centered y 32) (hd : w.d=1)
    (ht : A.valuation w.t≤1) (h0 : A.valuation w.c≤1)
    (jh : A.valuation J≤A.valuation a*A.valuation b) (kh : A.valuation k≤1)
include hc z hy hd ht h0 jh kh

theorem sample (ut : A.valuation t=1) :
    Approx A (path y w J t) (vary w t k) a b := by
  let v := A.valuation
  have zh : Basis A y (vary w t k) ρ a b :=
    ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have ih : v t⁻¹=1 := by rw [map_inv₀,ut,inv_one]
  have ku : v (k*t⁻¹^3)≤1 := by rw [map_mul,map_pow,ih,one_pow,mul_one];exact kh
  have bound : v (Force.signal y+(J*t-Force.valueH y w))≤v a*v b := by
    rw [show Force.signal y+(J*t-Force.valueH y w)=
      J*t-120*Force.evenHead y w*Force.oddHead y w by unfold Force.valueH;ring]
    apply v.map_sub_le
    · rw [map_mul,ut,mul_one]
      exact jh
    have c : v 120=1 := by simpa using hc.integer_unit 120 (by decide)
    rw [map_mul,map_mul,c,one_mul]
    exact mul_le_mul z.ea z.eb zero_le zero_le
  exact moved_estimate hc zh ⟨ih.le,ht,ku,h0⟩ _ bound hy hd

theorem transfer (ts : A.valuation t≤1) (i : Fin 11) (hi : i≠0) :
    A.valuation (54*expressed (path y w J t) w (J/3) t k i-
      flux (principal (bare y w)) t J k 1 i)<size (A.valuation a) (A.valuation b) i := by
  rw [←eval_gap hy]
  apply sampling _ (fun n h => hc.integer_unit n h) t ts
  intro n hn
  have u : A.valuation (n:K)=1 := hc.integer_unit n hn
  have nz : (n:K)≠0 := Nat.cast_ne_zero.mpr hn
  have c : A.valuation (54:K)=1 := by simpa using hc.integer_unit 54 (by decide)
  have g := sample hc z hy hd ht h0 jh kh u
  rw [gap_value hy _ _ _ nz i hi,map_mul,map_mul,c,one_mul]
  have s : A.valuation (if i.val<4 then (n:K)^3 else 1)=1 := by
    split
    · rw [map_pow,u,one_pow]
    exact map_one _
  rw [s,one_mul]
  exact small g i hi

#print axioms sample
#print axioms transfer
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Projective recovery in the u/x³ coordinate. No bound on u is needed in the original solution. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : K[X]} {w : RowInput K} {p z k : K}

def ratio (w : RowInput K) := (w.x⁻¹)^3*w.u

theorem at_solution (m : Model v y w) (nx : w.x≠0) :
    ∀ i : Fin 11, i≠0 → expressed y w (η y w/3) w.x⁻¹ (ratio w) i=0 := by
  intro i hi
  have r := read_prefix m.center w
  have h : η y w/3=w.x*hOf y (T3 y w) := by
    unfold η
    linear_combination -(w.x/3)*r
  rw [read_expressed m.center (inv_mul_cancel₀ nx) h (by rfl) i hi,
    row,m.solve,adjust_zero _ _ (0 : Fin 11 → K) (fun _ => rfl) i,mul_zero]

omit [CharZero K] in
theorem at_target (y : K[X]) (w : RowInput K) (nx : w.x≠0) :
    path y w (η y w) w.x⁻¹=y := by
  have e : η y w*w.x⁻¹=Force.valueH y w := by unfold η;field_simp
  rw [path,e,sub_self,moved,map_zero,zero_mul,add_zero]

theorem line (y : K[X]) (w : RowInput K) (p z k : K) (nk : k≠0) (i : Fin 11)
    (hi : i=1 ∨ i=2 ∨ i=3)
    (h : expressed y w p z k i=0) :
    54*expressed y w p z 1 i+(k⁻¹-1)*(54*expressed y w p z 0 i)=0 := by
  apply mul_left_cancel₀ nk
  rw [mul_zero,mul_add,←mul_assoc k (k⁻¹-1),mul_sub,mul_inv_cancel₀ nk]
  rcases hi with rfl|rfl|rfl <;>
    norm_num [expressed,adjusted,vector] at h ⊢ <;>
    linear_combination 54*h

omit [CharZero K] in
theorem combine (q : Paired.Point K) (z J d : K) (i : Fin 11)
    (hi : i=1 ∨ i=2 ∨ i=3) :
    flux q z J 1 d i=flux q z J 1 1 i+(d-1)*flux q z J 0 1 i := by
  rcases hi with rfl|rfl|rfl <;> simp [flux,f1,f2,f3] <;> ring

theorem invariant (y : K[X]) (w : RowInput K) (p z k : K)
    (i : Fin 11) (hi : 4≤ i.val) :
    expressed y w p z 0 i=expressed y w p z k i := by
  fin_cases i <;> first | exact absurd hi (by decide) | rfl

omit [CharZero K] in
theorem constant (q : Paired.Point K) (z J d : K) (i : Fin 11) (hi : 4≤ i.val) :
    flux q z J 1 d i=flux q z J 0 1 i := by
  fin_cases i <;> first | exact absurd hi (by decide) | rfl

theorem realize (v : Valuation K Γ) (q : Paired.Point K) (y : K[X]) (w : RowInput K)
    (p z J k : K) (a b : Γ)
    (h : ∀ i : Fin 11, i≠0 → expressed y w p z k i=0)
    (r : ∀ s : K, v s≤1 → ∀ i : Fin 11, i≠0 →
      v (54*expressed y w p z s i-flux q z J s 1 i)<size a b i) :
    ∃ u d : K, v u≤1 ∧ v d≤1 ∧ (v u=1 ∨ v d=1) ∧
      ∀ i : Fin 11, i≠0 → v (flux q z J u d i)<size a b i := by
  rcases le_or_gt (v k) 1 with l|l
  · refine ⟨k,1,l,(map_one _).le,.inr (map_one _),?_⟩
    intro i hi
    have e := r k l i hi
    rw [h i hi,mul_zero,zero_sub,v.map_neg] at e
    exact e
  have inv : v k⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ l).le
  refine ⟨1,k⁻¹,(map_one _).le,inv,.inl (map_one _),?_⟩
  intro i hi
  have zero : v 0≤1 := by rw [map_zero];exact zero_le
  have e := r 0 zero i hi
  by_cases above : 4≤ i.val
  · rw [invariant y w p z k i above,h i hi,mul_zero,zero_sub,v.map_neg] at e
    rw [constant _ _ _ _ i above]
    exact e
  have f : i=1 ∨ i=2 ∨ i=3 := by omega
  rw [combine q z J k⁻¹ i f]
  exact interpolate inv (line y w p z k (v.pos_iff.mp (zero_lt_one.trans l)) i f (h i hi))
    e (r 1 (map_one _).le i hi)

#print axioms at_solution
#print axioms at_target
#print axioms line
#print axioms combine
#print axioms realize
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
