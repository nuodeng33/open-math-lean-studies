import FirstPeakOcticJetVerticalLines
import FirstPeakOcticPairedWallRegular
import FirstPeakOcticJetReciprocalLimit
import FirstPeakOcticJetOrientation
import FirstPeakOcticPairedReciprocal

/-! A normalized sample of the true eleven rows differs strictly from the homogeneous system. This estimate allows all integral samples of c and u. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
open InverseX (row)
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}

def slot (w : RowInput K) (c u : K) := Jet.atU (shift w c) u
def pin (y : K[X]) (w : RowInput K) (a b : K) := chart y (slot w 0 0) a b
def controlled (q : Point K) (c u : K) := Paired.atU (atC q c) u 1

theorem eqn {i : Fin 11} {a b : K} (h : InverseX.Approx A y w a b) :
    A.valuation (row y w i.val-raw (principal (bare y w)) i)<
      InverseX.size (A.valuation a) (A.valuation b) i := by
  fin_cases i
  · exact h.e0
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

omit [CharZero K] in
theorem slot_basis (z : Basis A y w ρ a b) (c u : K) :
    Basis A y (slot w c u) ρ a b :=
  ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩

omit [CharZero K] in
theorem mounted (z : Integral A (pin y w a b)) {c u : K}
    (h : A.valuation c≤1) (k : A.valuation u≤1) :
    Integral A (controlled (pin y w a b) c u) :=
  ⟨z.ix,z.it,h,(map_one _).le,k,z.ia,z.iF,z.iS,z.ib,z.ig,z.ir,z.iN,z.iP,z.iQ,z.iL,z.iZ⟩

omit [CharZero K] in
theorem high_raw_zero_t (q : Point K) (i : Fin 11) (hi : i.val<4) :
    raw {q with t:=0} i=raw q i := by
  fin_cases i
  · norm_num [Paired.raw,Paired.h0]
  · norm_num [Paired.raw,Paired.h1]
  · norm_num [Paired.raw,Paired.h2]
  · norm_num [Paired.raw,Paired.h3]
  all_goals exact absurd hi (by decide)

variable [Algebra PencilField K]
theorem raw_bound (hc : CenteredAtZero A.valuation) {q : Point K}
    (z : Integral A q) (i : Fin 11) : A.valuation (raw q i)≤1 := by
  have q54 : A.valuation (54:K)=1 := by simpa using hc.integer_unit 54 (by decide)
  obtain ⟨r,e⟩ := raw_integral A.subtype (integralPoint q z) i
  have k : A.valuation (A.subtype r)≤1 := (A.valuation_le_one_iff _).mpr r.property
  rw [e,up,map_mul,q54,one_mul] at k
  exact k

variable (hc : CenteredAtZero A.valuation) (z : Basis A y w ρ a b)
    (hy : Centered y 32) (hd : w.d=1)
    (hx : A.valuation w.x≤1) (ht : A.valuation w.t≤1)

include hc z hy hd hx ht
theorem sample_error {c u : K} (cl : A.valuation c≤1) (ul : A.valuation u≤1)
    (i : Fin 11) :
    let q := controlled (pin y w a b) c u
    A.valuation (row y (slot w c u) i.val/Paired.factor a b i-raw q i)<1 := by
  let v := A.valuation
  let p := principal (bare y (slot w c u))
  have h := InverseX.moved_estimate hc (slot_basis z c u) ⟨hx,ht,ul,cl⟩ 0
    (by rw [add_zero,z.powers.lower];exact z.sizes.signal) hy hd
  rw [show InverseX.moved y 0=y by simp [InverseX.moved]] at h
  have e := eqn (i:=i) h
  have sa := v.pos_iff.mp z.sizes.up
  have sb := v.pos_iff.mp z.sizes.vp
  have np : Paired.factor a b i≠0 := by
    unfold Paired.factor
    split
    · exact sa
    split
    · exact sb
    exact mul_ne_zero sa sb
  change v (_-raw p i)<_ at e
  rw [raw_scale p sa sb,←InverseX.factor_size] at e
  change v (_-raw (normalized p a b) i)<1
  rw [←div_mul_cancel₀ (row y (slot w c u) i.val) np,
    mul_comm _ (Paired.factor a b i),←mul_sub] at e
  exact InverseX.strict e

#print axioms eqn
#print axioms slot_basis
#print axioms mounted
#print axioms raw_bound
#print axioms sample_error
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! At a pole of c the high rows can be normalized without assuming u integral. The projective coordinate is retained through the first face. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
open InverseX (row)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation) (z : Basis A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (hx : A.valuation w.x≤1) (ht : A.valuation w.t≤1)
include hc z m hd hx ht

omit ht in
theorem high_samples :
    let v := A.valuation
    let q := pin y w a b
    ∃ u d : K, v u≤1 ∧ v d≤1 ∧ (v d=1 ∨ v u=1) ∧
      (1<v w.u → v d<1) ∧ (v w.u≤1 → u=w.u ∧ d=1) ∧
      ∀ i : Fin 11, i.val<4 → v (raw (Paired.atU q u d) i)<1 := by
  let v := A.valuation
  let q := pin y w a b
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have z0 : Basis A y {w with t:=0} ρ a b :=
    ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have err {u : K} (hu : v u≤1) (i : Fin 11) (hi : i.val<4) :
      v (row y (slot w 0 u) i.val/Paired.factor a b i-raw (controlled q 0 u) i)<1 := by
    have e := sample_error hc z0 m.center hd hx zer zer hu i
    have same (j : ℕ) (hj : j=7 ∨ j=6 ∨ j=5 ∨ j=3) :
        (secS y (slot {w with t:=0} 0 u)).coeff j=(secS y (slot w 0 u)).coeff j := by
      rcases hj with rfl|t
      · rw [high_eq_seven m.center,high_eq_seven m.center];rfl
      rw [cubic_shift m.center _ _ t,cubic_shift m.center (slot w 0 u) _ t]
      rfl
    have eq (j : Fin 11) (hj : j.val<4) :
        rows y (slot {w with t:=0} 0 u) j=rows y (slot w 0 u) j := by
      fin_cases j
      · exact same 7 (by decide)
      · exact same 6 (by decide)
      · exact same 5 (by decide)
      · exact same 3 (by decide)
      all_goals exact absurd hj (by decide)
    have r : row y (slot {w with t:=0} 0 u) i.val=row y (slot w 0 u) i.val := by
      fin_cases i
      · exact eq 0 (by decide)
      · exact eq 1 (by decide)
      · exact eq 2 (by decide)
      · norm_num [row,adjusted,eq 3 (by decide),eq 1 (by decide),eq 2 (by decide)]
      all_goals exact absurd hi (by decide)
    have a : raw (controlled (pin y {w with t:=0} a b) 0 u) i=raw (controlled q 0 u) i := by
      have e : controlled (pin y {w with t:=0} a b) 0 u = {controlled q 0 u with t:=0} := rfl
      rw [e]
      exact high_raw_zero_t _ _ hi
    dsimp only at e
    rw [r,a] at e
    exact e
  rcases le_or_gt (v w.u) 1 with h|h
  · refine ⟨w.u,1,h,(map_one _).le,.inl (map_one _),
      fun e => False.elim (h.not_gt e),fun _ => ⟨rfl,rfl⟩,?_⟩
    intro i hi
    have e := err h i hi
    have l : row y (slot w 0 w.u) i.val=0 := high_zero m i hi
    rw [l,zero_div,zero_sub,v.map_neg] at e
    exact e
  have t : v w.u⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ h
  refine ⟨1,w.u⁻¹,(map_one _).le,t.le,.inr (map_one _),fun _ => t,
    fun e => False.elim (h.not_ge e),?_⟩
  intro i hi
  have l := err zer i hi
  by_cases eq : i=0
  · subst i
    have x : row y (slot w 0 0) 0=0 := head_zero m 0
    change v (row y (slot w 0 0) 0/_-raw (controlled q 0 0) 0)<1 at l
    rw [x,zero_div,zero_sub,v.map_neg] at l
    exact l
  have k : i=1 ∨ i=2 ∨ i=3 := by omega
  have s := err (map_one _).le i hi
  have p := change_high m (v.pos_iff.mp (zero_lt_one.trans h)) i k
  have n : row y (slot w 0 1) i.val/Paired.factor a b i+
      (w.u⁻¹-1)*(row y (slot w 0 0) i.val/Paired.factor a b i)=0 := by
    rw [←mul_div_assoc,←add_div]
    exact (congrArg (· /Paired.factor a b i) p).trans (zero_div _)
  change v (raw (Paired.atU q 1 w.u⁻¹) i)<1
  rw [raw_interp q w.u⁻¹ i k]
  exact Paired.interpolate t.le n l s

variable (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
include source in
theorem low_samples (pole : 1<A.valuation w.c) (i : Fin 11) (hi : 4≤ i.val) :
    let q := pin y w a b
    A.valuation (raw (atC q 1) i-raw (atC q 0) i)<1 := by
  let v := A.valuation
  let q := pin y w a b
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have f : Free A (slot w 0 0) := ⟨hx,ht,zer,zer⟩
  have fit := chart_bounds hc source (slot_basis z 0 0) f
  have c0 := v.pos_iff.mp (zero_lt_one.trans pole)
  have inv : v w.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have l := sample_error hc z m.center hd hx ht zer zer i
  have h := sample_error hc z m.center hd hx ht (map_one _).le zer i
  have eq := change_low m c0 i hi
  have t : row y (slot w 1 0) i.val/Paired.factor a b i=
      (1-w.c⁻¹)*(row y (slot w 0 0) i.val/Paired.factor a b i) := by
    rw [←mul_div_assoc]
    apply congrArg (· /Paired.factor a b i)
    change row y (slot w 1 0) i.val + (w.c⁻¹-1)*row y (slot w 0 0) i.val = 0 at eq
    linear_combination eq
  rw [t] at h
  have e := criterion inv (raw_bound hc (mounted fit zer zer) i) l h
  rw [controlled,controlled,raw_unused _ _ _ _ hi,raw_unused _ _ _ _ hi] at e
  exact e

#print axioms high_samples
#print axioms low_samples
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
