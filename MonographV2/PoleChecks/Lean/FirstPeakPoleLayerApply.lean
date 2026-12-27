import FirstPeakPoleLayerCoordinates
import FirstPeakPoleLayerQuota
import FirstPeakPoleLayerOuter

/-! Test the linear and terminal obstructions in the ambient residue field on the original independent labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}

structure Generic {F : Type} [Field F] [CharZero F] (y : Fin 31 → F) : Prop where
  linear : linearForm (y 30) (y 27) (y 28) (y 25)≠0
  excluded : ∀ x : Fin 9 → F, relation (code x y 0)≠0

def linNum {F : Type} [CommRing F] (y : Fin 31 → F) :=
  40*y 30^2*y 29^2-40*y 30*y 27*y 29-5*y 27^2-48*y 28*y 29^2+60*y 25*y 29

theorem linNum_nz : (linNum MvPolynomial.X : MvPolynomial (Fin 31) ℚ)≠0 := by
  intro h
  let y : Fin 31 → ℚ := fun i => if i=27 then 1 else 0
  have v := congrArg (MvPolynomial.aeval y) h
  norm_num [linNum,y] at v

theorem nonzero_form {F : Type} [Field F] [CharZero F] (y : Fin 31 → F)
    (h : AlgebraicIndependent ℚ y) : linearForm (y 30) (y 27/y 29) (y 28) (y 25/y 29)≠0 := by
  have a : Function.Injective (MvPolynomial.aeval y : MvPolynomial (Fin 31) ℚ →ₐ[ℚ] F) := h
  have p : linNum y≠0 := by
    simpa only [linNum,map_add,map_sub,map_mul,map_pow,map_ofNat,MvPolynomial.aeval_X] using
      (map_ne_zero_iff _ a).mpr linNum_nz
  have z := h.ne_zero 29
  intro e
  apply p
  unfold linearForm at e
  unfold linNum
  linear_combination (norm := (field_simp;ring)) (y 29)^2*e

omit [CharZero K] in
theorem generic_at [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation) :
    Generic (red A ∘ label K) := by
  let y : Fin 31 → ResidueField A := fun i => red A (constants K i)
  have a : AlgebraicIndependent ℚ y := residual_labels hc
  have even (i : Fin 31) (hi : i.val%2=0) : red A (label K i)=y i := by
    rw [FiniteLayer.label,ite_eq_left hi]
  have odd (i : Fin 31) (hi : i.val%2≠0) : red A (label K i)=y i/y 29 := by
    have k : label K i*constants K 29=constants K i := by
      rw [FiniteLayer.label,ite_eq_right hi,div_mul_cancel₀ _
        (A.valuation.ne_zero_iff.mp ((unit_coeff hc 29).trans_ne one_ne_zero))]
    apply (eq_div_iff (a.ne_zero 29)).mpr
    change _ * red A (constants K 29)=red A (constants K i)
    rw [←red_mul (label_bound hc _).le (unit_coeff hc _).le,k]
  constructor
  · simp only [Function.comp_apply,even 30 (by decide),odd 27 (by decide),
      even 28 (by decide),odd 25 (by decide)]
    exact nonzero_form y a
  intro x e
  exact obstruction y a _ e (even 30 (by decide)) (odd 27 (by decide))
    (even 28 (by decide)) (odd 25 (by decide)) (even 26 (by decide))
    (even 24 (by decide)) (odd 23 (by decide)) (odd 21 (by decide))

#print axioms nonzero_form
#print axioms generic_at
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Between the two physical rates each coordinate participating in a strict maximum has zero residue. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
variable [CharZero (ResidueField A)] (h : Prepared A ρ Y w)
    (hc : CenteredAtZero A.valuation) (hp : 1<A.valuation w.c)
    (gen : Generic (red A ∘ label K))
include h hc hp gen

theorem along [Algebra ℚ A] (s t : Side) (u v : A)
    (hu : A.valuation (u:K)<1) (e : (u:K)*(v:K)=ρ)
    (x : Fin 9 → A)
    (hx : Represents ρ Y w ρ (depth s t (u:K) (v:K)) (slope s t (u:K) (v:K)) (A.subtype ∘ x)) :
    ∃ k : ℕ → A,
      Weighted.Witness (rat A.subtype) (rat (residue A)) A.valuation s t u v k w.c ∧
      linearForm (residue A (k 11)) (residue A (k 12)) (residue A (k 13)) (residue A (k 14))≠0 ∧
      residue A ∘ k=code (residue A ∘ x) (red A ∘ label K) 0 := by
  obtain ⟨k,r,m⟩ := physical_witness h hc hp s t u v hu (by rw [e]) x (by rw [e];exact hx)
  have tag : labelsAt ρ ρ=label K := by
    funext i
    rw [labelsAt,div_self h.scale,one_pow,one_mul]
  rw [e,tag] at m
  refine ⟨k,r,?_,m⟩
  change linearForm ((residue A ∘ k) 11) ((residue A ∘ k) 12)
    ((residue A ∘ k) 13) ((residue A ∘ k) 14)≠0
  rw [m]
  exact gen.linear

theorem band_zero {δ u v : K} {s t : Side} (p : Band A.valuation ρ δ s t u v)
    (x : Fin 9 → A)
    (hx : Represents ρ Y w ρ (depth s t u v) (slope s t u v) (A.subtype ∘ x)) :
    ∀ i, i≠1 ∨ A.valuation ρ^2<A.valuation δ → residue A (x i)=0 := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A _ p.top.le
  let b := liftTo A _ p.lower
  obtain ⟨k,r,l,m⟩ := along h hc hp gen s t a b p.top p.physical x hx
  have zero : A.valuation v<1 → residue A b=0 := ((reduction A).kernel b).mp
  have id : v=1 → b=1 := fun e => Subtype.ext e
  have pair : vanishing (residue A ∘ k) ∧
      (A.valuation ρ^2<A.valuation δ → residue A (k 2)=0) := by
    rcases p.choice with ⟨rfl,rfl,j⟩|⟨rfl,rfl,j,f⟩
    · rcases j with j|⟨j,f⟩
      · obtain ⟨o,d⟩ := first_band r true (zero j) l
        exact ⟨o,fun _ => d rfl⟩
      exact ⟨(first_band r false (by change residue A b=1;rw [id j,map_one]) l).1,fun z => (f.not_gt z).elim⟩
    rcases j with j|j
    · exact ⟨second_band r (zero j) l,fun z => (f.not_gt z).elim⟩
    rw [id j] at r
    have eta : (residue A ∘ k) 16=0 := by rw [m];rfl
    have rel := final_band r eta l
    have tag : rat (residue A) ∘ k=code (residue A ∘ x) (red A ∘ FiniteLayer.label K) 0 := m
    exact (gen.excluded (residue A ∘ x) ((congrArg relation tag).symm.trans rel)).elim

  change vanishing (residue A ∘ k) ∧
    (A.valuation ρ^2<A.valuation δ → (residue A ∘ k) 2=0) at pair
  rw [m] at pair
  obtain ⟨⟨z,d,f,g,n,o,q,j⟩,y⟩ := pair
  intro i hi
  fin_cases i
  · exact z
  · exact y (hi.resolve_left (not_not.mpr rfl))
  · exact d
  · exact f
  · exact g
  · exact n
  · exact o
  · exact q
  exact j

theorem no_terminal (x : Fin 9 → A)
    (hx : Represents ρ Y w ρ (ρ^4) (ρ^6) (A.subtype ∘ x)) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A _ h.small.le
  obtain ⟨k,r,l,m⟩ := along h hc hp gen .inner .meeting a 1 h.small (mul_one _) x
    (by change Represents ρ Y w ρ (ρ^4*1^2) (ρ^6*1^6) _;rw [one_pow,one_pow,mul_one,mul_one];exact hx)
  have eta : (residue A ∘ k) 16=0 := by rw [m];rfl
  have rel := final_band r eta l
  have tag : rat (residue A) ∘ k=code (residue A ∘ x) (red A ∘ FiniteLayer.label K) 0 := m
  exact gen.excluded (residue A ∘ x) ((congrArg relation tag).symm.trans rel)

#print axioms along
#print axioms band_zero
#print axioms no_terminal
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! A maximizing coordinate between the physical scale and its fourth power must have strictly submaximal valuation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
variable [CharZero (ResidueField A)] (h : Prepared A ρ Y w)
    (hc : CenteredAtZero A.valuation) (hp : 1<A.valuation w.c)
    (gen : Generic (red A ∘ label K))
include h hc hp gen

theorem smaller [IsAlgClosed K] {δ : K}
    (lo : A.valuation (ρ^4)<A.valuation δ) (x : Fin 9 → A)
    (e : Lift.Reduction.Represents A.subtype grades (masked A.valuation ρ (moved ρ Y w)) δ x)
    (i : Fin 9) : residue A (x i)=0 := by
  have dp : 0<A.valuation δ := zero_le.trans_lt lo
  have below (j : Fin 9) :
      A.valuation (masked A.valuation ρ (moved ρ Y w) j)≤A.valuation δ^grades j := by
    rw [e j,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one (x j))
  apply ((reduction A).kernel _).mp
  apply (mul_lt_mul_iff_right₀ (pow_pos dp (grades i))).mp
  rw [mul_one,←map_pow,←map_mul,←e i,map_pow]
  by_cases m : included A.valuation ρ (moved ρ Y w) i
  swap
  · rw [masked,ite_eq_right m,map_zero]
    exact pow_pos dp _
  rw [masked,ite_eq_left m]
  have first := outer_strict h hc hp
  rcases le_or_gt (A.valuation ρ) (A.valuation δ) with large|small
  · exact (first i).trans_le (pow_le_pow_left₀ zero_le large _)
  rw [map_pow] at lo
  obtain ⟨s,t,u,v,r⟩ := pick_band A.valuation ρ δ h.scale h.small lo.le small
  obtain ⟨y,rep⟩ := realize (A:=A) (moved ρ Y w) r.size r.ninth h.scale
    (A.valuation.pos_iff.mp dp) (cover (first 4) below)
  have active : i≠1 ∨ A.valuation ρ^2<A.valuation δ := by
    by_cases z : i=1
    swap
    · exact Or.inl z
    right
    have q := below i
    rw [masked,ite_eq_left m] at q
    have lt := (m.2 z).trans_le q
    subst i
    by_contra! h'
    apply lt.not_ge
    change A.valuation δ^3≤_
    rw [show (6:ℕ)=2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ zero_le h' _
  have van := band_zero h hc hp gen r y rep i active
  have k : quota (A.valuation ρ) (A.valuation δ) i=A.valuation δ^grades i := by
    rw [quota,ite_eq_right m.1]
    by_cases a : i=1
    swap
    · rw [ite_eq_right a]
    have lt := active.resolve_left (not_not.mpr a)
    have g : A.valuation ρ^6≤A.valuation δ^3 := by
      rw [show (6:ℕ)=2*3 from rfl,pow_mul]
      exact pow_le_pow_left₀ zero_le lt.le _
    rw [ite_eq_left a,max_eq_left g,a]
    rfl
  rw [rep i,map_mul,quota_eq _ _ _ _ r.size r.ninth,k]
  exact mul_lt_of_lt_one_right (pow_pos dp _) (((reduction A).kernel _).mpr van)

#print axioms smaller
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! At the fourth physical power the terminal equation contradicts algebraic independence for a pole in the constant term. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
variable [CharZero (ResidueField A)] (h : Prepared A ρ Y w)
    (hc : CenteredAtZero A.valuation) (hp : 1<A.valuation w.c)
    (gen : Generic (red A ∘ label K))
include h hc hp gen

theorem forbidden [IsAlgClosed K] : False := by
  have small (i : Fin 9) : A.valuation (masked A.valuation ρ (moved ρ Y w) i)<1 := by
    rw [masked]
    split
    · exact moved_small h hc i
    rw [map_zero]
    exact zero_lt_one
  obtain ⟨x,e⟩ := (reduction A).force grades positive (masked A.valuation ρ (moved ρ Y w))
    small (ρ^4) (pow_ne_zero _ h.scale) (fun _ lo _ => smaller h hc hp gen lo)
  have bound (i : Fin 9) :
      A.valuation (masked A.valuation ρ (moved ρ Y w) i)≤A.valuation (ρ^4)^grades i := by
    rw [e i,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one (x i))
  have b : A.valuation (ρ^6)=max (A.valuation (ρ^4)^3) (A.valuation ρ^6) := by
    rw [map_pow,map_pow,←pow_mul,max_eq_right]
    exact pow_le_pow_of_le_one zero_le h.small.le (by decide)
  obtain ⟨y,k⟩ := realize (A:=A) (d:=ρ^4) (moved ρ Y w) rfl b h.scale
    (pow_ne_zero _ h.scale) (cover (outer_strict h hc hp 4) bound)
  exact no_terminal h hc hp gen y k

omit gen [CharZero (ResidueField A)] in
theorem polar_impossible [IsAlgClosed K] : False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  exact forbidden h hc hp (generic_at hc)

#print axioms forbidden
#print axioms polar_impossible
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
