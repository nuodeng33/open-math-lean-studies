import BRowNaturalFull
import NormalB.Labels
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import StagesB.Scale
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card

/-! Chapter 3, section 3.7. An integral input is equivalent to an integral row
when the target is integral. Both components of each dual number are kept. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open OrderedB BRowBridge BRawRing Polynomial IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 20000

section
variable {A K : Type} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]

theorem local_image_iff (v : HeightOneSpectrum A) (ι : Localization.AtPrime v.asIdeal →+* K)
    (hi : ∀ a : A, ι (algebraMap A (Localization.AtPrime v.asIdeal) a) = algebraMap A K a)
    (x : K) : (∃ y, ι y = x) ↔ v.valuation K x ≤ 1 := by
  let T := Localization.AtPrime v.asIdeal
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj v.asIdeal.primeCompl y
    change y * algebraMap A T b.val = algebraMap A T a at h
    have H := congrArg ι h
    rw [map_mul,hi,hi] at H
    have hb : v.valuation K (algebraMap A K b.val) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr b.property
    have Hv := congrArg (v.valuation K) H
    rw [map_mul,hb,mul_one] at Hv
    exact Hv.trans_le (v.valuation_le_one a)
  intro hx
  obtain ⟨a,b,h⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  refine ⟨IsLocalization.mk' T a b,?_⟩
  have hb : (algebraMap A K b.val) ≠ 0 := by
    intro h0
    have h1 : v.valuation K (algebraMap A K b.val) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr b.property
    rw [h0,map_zero] at h1
    exact zero_ne_one h1
  apply mul_right_cancel₀ hb
  rw [h,←hi,←map_mul,IsLocalization.mk'_spec,hi]
end

section
variable {R S : Type} [CommRing R] [CommRing S]
def dualMap (i : R →+* S) : DualNumber R →+* DualNumber S where
  toFun z := ⟨i z.fst,i z.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    ext
    · exact map_add i x.fst y.fst
    · exact map_add i x.snd y.snd
  map_mul' x y := by
    ext
    · exact map_mul i x.fst y.fst
    · change i (x.fst*y.snd+x.snd*y.fst)=i x.fst*i y.snd+i x.snd*i y.fst
      rw [map_add,map_mul,map_mul]

def scalarLift (i : R →+* S) (x : S) : Prop := ∃ a, i a = x
def both (i : R →+* S) (z : DualNumber S) : Prop := scalarLift i z.fst ∧ scalarLift i z.snd

def rowLift (i : R →+* S) (w : RowInput (DualNumber S)) : Prop :=
  both i w.a ∧ both i w.b ∧ both i w.d ∧ both i w.f ∧ both i w.g ∧
  both i w.x ∧ both i w.t ∧ both i w.u ∧ both i w.c ∧ both i w.s ∧ both i w.r

theorem both_iff (i : R →+* S) (z : DualNumber S) :
    both i z ↔ ∃ a, dualMap i a = z := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,b⟩,TrivSqZeroExt.ext ha hb⟩
  rintro ⟨a,rfl⟩
  exact ⟨⟨a.fst,rfl⟩,⟨a.snd,rfl⟩⟩

def packed (c : Fin 31 → ℕ) (x : AffineB.Labels S) (j : Fin 31) : DualNumber S :=
  if c j % 2 = 0 then ⟨x j,0⟩ else ⟨0,x j⟩

theorem packed_iff (i : R →+* S) (c : Fin 31 → ℕ) (x : AffineB.Labels S) (j : Fin 31) :
    both i (packed c x j) ↔ scalarLift i (x j) := by
  have h : scalarLift i 0 := ⟨0,map_zero i⟩
  by_cases he : c j % 2 = 0
  · rw [show packed c x j = (⟨x j,0⟩ : DualNumber S) from ite_eq_left he]
    exact ⟨fun t => t.1,fun t => ⟨t,h⟩⟩
  rw [show packed c x j = (⟨0,x j⟩ : DualNumber S) from ite_eq_right he]
  exact ⟨fun t => t.2,fun t => ⟨h,t⟩⟩

variable [Algebra ℚ (DualNumber R)] [Algebra ℚ (DualNumber S)]
def dualAlg (i : R →+* S) : DualNumber R →ₐ[ℚ] DualNumber S :=
  {dualMap i with commutes' := fun c => DFunLike.congr_fun (Subsingleton.elim
    ((dualMap i).comp (algebraMap ℚ (DualNumber R))) (algebraMap ℚ (DualNumber S))) c}

theorem rowLift_iff (i : R →+* S) (w : RowInput (DualNumber S)) :
    rowLift i w ↔ ∃ W, mapInput (dualAlg i) W = w := by
  simp only [rowLift,both_iff]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨d,hd⟩,⟨f,hf⟩,⟨g,hg⟩,⟨x,hx⟩,⟨t,ht⟩,⟨u,hu⟩,
      ⟨c,hc⟩,⟨s,hs⟩,⟨r,hr⟩⟩
    exact ⟨⟨a,b,d,f,g,x,t,u,c,s,r⟩,rowInput_ext ha hb hd hf hg hx ht hu hc hs hr⟩
  rintro ⟨W,rfl⟩
  exact ⟨⟨W.a,rfl⟩,⟨W.b,rfl⟩,⟨W.d,rfl⟩,⟨W.f,rfl⟩,⟨W.g,rfl⟩,
    ⟨W.x,rfl⟩,⟨W.t,rfl⟩,⟨W.u,rfl⟩,⟨W.c,rfl⟩,⟨W.s,rfl⟩,⟨W.r,rfl⟩⟩

variable [Nontrivial R] [Nontrivial S]

/-- The two inverse coordinate maps commute with the integral model. -/
theorem lift_input_iff (i : R →+* S) (z y : AffineB.Labels (DualNumber S))
    (hy : ∀ j, both i (y j)) (hF : AffineB.F z = NormalB.target y) :
    (∀ j, both i (z j)) ↔ rowLift i (origInput z) := by
  let φ := dualAlg i
  rw [rowLift_iff]
  constructor
  · intro hz
    choose a ha using fun j => (both_iff i _).mp (hz j)
    have haz : φ ∘ a = z := funext ha
    have hmap : (AffineB.F a).map φ.toRingHom = AffineB.F z := by
      rw [AffineB.map_F]
      exact congrArg AffineB.F haz
    let W := origInput a
    have hr := rows_map φ (AffineB.F_top a) W
    have he := recover_map φ (AffineB.F_top a) W
    rw [hmap,show rows (AffineB.F a) W=0 from original_rows a] at hr
    rw [hmap,show recover (AffineB.F a) W=a from recover_extract a,haz] at he
    have hw : rows (AffineB.F z) (mapInput φ W) = 0 := by
      rw [←hr]
      funext j
      exact map_zero φ
    refine ⟨W,?_⟩
    have hx := extract_clean (AffineB.F_top z) (mapInput φ W) hw
    rw [←he] at hx
    exact hx.symm
  rintro ⟨W,hW⟩
  choose a ha using fun j => (both_iff i _).mp (hy j)
  have hay : φ.toRingHom ∘ a = y := funext ha
  have he := recover_map φ (NormalB.target_top a) W
  rw [NormalB.target_map,hay,←hF,show mapInput φ W=origInput z from hW,recover_extract] at he
  intro j
  exact (both_iff i _).mpr ⟨_,congrFun he j⟩
end

#print axioms local_image_iff
#print axioms both_iff
#print axioms rowLift_iff
#print axioms packed_iff
#print axioms lift_input_iff
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open BRowBridge Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {S Γ : Type} [Field S] [LinearOrderedCommGroupWithZero Γ] (v : Valuation S Γ)

def bounded (z : DualNumber S) : Prop := v z.fst ≤ 1 ∧ v z.snd ≤ 1

def allBounds (w : RowInput (DualNumber S)) : Prop :=
  bounded v w.a ∧ bounded v w.b ∧ bounded v w.d ∧ bounded v w.f ∧ bounded v w.g ∧
  bounded v w.x ∧ bounded v w.t ∧ bounded v w.u ∧ bounded v w.c ∧ bounded v w.s ∧ bounded v w.r

def colors (w : RowInput (DualNumber S)) : Prop :=
  w.a.snd=0 ∧ w.b.fst=0 ∧ w.d.snd=0 ∧ w.f.snd=0 ∧ w.g.fst=0 ∧
  w.x.snd=0 ∧ w.t.snd=0 ∧ w.u.snd=0 ∧ w.c.snd=0 ∧ w.s.snd=0 ∧ w.r.fst=0

/-- The eight even slots and the three first-order slots retained by extraction. -/
theorem eleven (w : RowInput (DualNumber S)) (h : colors w) :
    allBounds v w ↔
      v w.a.fst ≤ 1 ∧ v w.d.fst ≤ 1 ∧ v w.f.fst ≤ 1 ∧ v w.s.fst ≤ 1 ∧
      v w.t.fst ≤ 1 ∧ v w.c.fst ≤ 1 ∧ v w.x.fst ≤ 1 ∧ v w.u.fst ≤ 1 ∧
      v w.b.snd ≤ 1 ∧ v w.g.snd ≤ 1 ∧ v w.r.snd ≤ 1 := by
  obtain ⟨ha,hb,hd,hf,hg,hx,ht,hu,hc,hs,hr⟩ := h
  have h0 : v 0 ≤ 1 := by rw [map_zero]; exact zero_le
  simp only [allBounds,bounded,ha,hb,hd,hf,hg,hx,ht,hu,hc,hs,hr,h0,true_and,and_true]
  exact ⟨fun ⟨a,b,d,f,g,x,t,u,c,s,r⟩ => ⟨a,d,f,s,t,c,x,u,b,g,r⟩,
    fun ⟨a,d,f,s,t,c,x,u,b,g,r⟩ => ⟨a,b,d,f,g,x,t,u,c,s,r⟩⟩

variable {R : Type} [CommRing R] [Nontrivial R]
  [Algebra ℚ (DualNumber R)] [Algebra ℚ (DualNumber S)]

theorem bounded_raw_iff (i : R →+* S) (hi : ∀ x, scalarLift i x ↔ v x ≤ 1)
    (c d : Fin 31 → ℕ) (z y : AffineB.Labels S) (hy : ∀ j, v (y j) ≤ 1)
    (hF : AffineB.F (packed c z) = NormalB.target (packed d y)) :
    (∀ j, scalarLift i (z j)) ↔ allBounds v (origInput (packed c z)) := by
  have hY : ∀ j, both i (packed d y j) := fun j =>
    (packed_iff i d y j).mpr ((hi _).mpr (hy j))
  have hr := lift_input_iff i _ _ hY hF
  refine (forall_congr' fun j => (packed_iff i c z j).symm).trans (hr.trans ?_)
  simp only [rowLift,both,hi,allBounds,bounded]

#print axioms bounded
#print axioms allBounds
#print axioms colors
#print axioms eleven
#print axioms bounded_raw_iff
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Projection to the first-even ordinary coordinates. Only the first components
are required to be integral, including the three zero components. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open OrderedB BRowBridge Polynomial
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {S R Γ : Type} [CommRing R] [Nontrivial R] [Field S]
    [Algebra ℚ R] [Algebra ℚ S] [Algebra ℚ (DualNumber S)]
    [LinearOrderedCommGroupWithZero Γ]

def forgetOdd : DualNumber S →+* S where
  toFun a := a.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def rationalMap {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (i : A →+* B) : A →ₐ[ℚ] B :=
  {i with commutes' := fun c => DFunLike.congr_fun (Subsingleton.elim
    (i.comp (algebraMap ℚ A)) (algebraMap ℚ B)) c}

def firstBounds (v : Valuation S Γ) (w : RowInput (DualNumber S)) : Prop :=
  v w.a.fst ≤ 1 ∧ v w.b.fst ≤ 1 ∧ v w.d.fst ≤ 1 ∧ v w.f.fst ≤ 1 ∧ v w.g.fst ≤ 1 ∧
  v w.x.fst ≤ 1 ∧ v w.t.fst ≤ 1 ∧ v w.u.fst ≤ 1 ∧ v w.c.fst ≤ 1 ∧ v w.s.fst ≤ 1 ∧ v w.r.fst ≤ 1

theorem first_bounds_recover (v : Valuation S Γ) (i : R →+* S)
    (hi : ∀ x, scalarLift i x ↔ v x ≤ 1)
    (c d : Fin 31 → ℕ) (z y : AffineB.Labels S) (hy : ∀ j, v (y j) ≤ 1)
    (w : RowInput (DualNumber S))
    (hr : recover (NormalB.target (packed d y)) w = packed c z)
    (hw : firstBounds v w) :
    ∀ j, c j % 2 = 0 → v (z j) ≤ 1 := by
  let φ := rationalMap (forgetOdd (S := S))
  let ι := rationalMap i
  have hY (j) : scalarLift i (φ (packed d y j)) := by
    exact ((packed_iff i d y j).mpr ((hi _).mpr (hy j))).1
  choose a ha using hY
  have hay : ι.toRingHom ∘ a = φ.toRingHom ∘ packed d y := funext ha
  unfold firstBounds at hw
  simp only [←hi,scalarLift] at hw
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩,⟨F,hF⟩,⟨G,hG⟩,⟨X₀,hX⟩,⟨T,hT⟩,⟨U,hU⟩,⟨C₀,hC⟩,
    ⟨S₀,hS⟩,⟨R₀,hR⟩⟩ := hw
  let W : RowInput R := ⟨A,B,D,F,G,X₀,T,U,C₀,S₀,R₀⟩
  have hW : mapInput ι W = mapInput φ w :=
    rowInput_ext hA hB hD hF hG hX hT hU hC hS hR
  have he := recover_map ι (NormalB.target_top a) W
  have hp := recover_map φ (NormalB.target_top (packed d y)) w
  rw [NormalB.target_map,hay,hW] at he
  rw [NormalB.target_map,hr] at hp
  intro j hj
  apply (hi _).mp
  have h := congrFun (he.trans hp.symm) j
  change i (recover (NormalB.target a) W j) = φ (packed c z j) at h
  rw [show packed c z j = (⟨z j,0⟩ : DualNumber S) from ite_eq_left hj] at h
  exact ⟨_,h⟩

#print axioms forgetOdd
#print axioms rationalMap
#print axioms firstBounds
#print axioms first_bounds_recover
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Keep the mixed column when rescaling the two independent directions. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


theorem first_homogeneous {R : Type} [CommRing R] (b : R) (x : Labels R) :
    G₀ (scale src₁ b x) = scale dst₁ b (G₀ x) := by
  let f := compRingHom (C b * X)
  have h : f ∘ lift src₁ x = lift src₁ (scale src₁ b x) := by
    funext i
    simp only [Function.comp_apply,lift,scale,f,coe_compRingHom_apply,
      C_comp,X_comp,map_mul,mul_pow,map_pow,mul_assoc]
  funext j
  have hr := congrArg (fun p : R[X][X] => p.coeff j.val) (map_F f (lift src₁ x))
  rw [h] at hr
  change ((F (lift src₁ x)).map f).coeff j.val = _ at hr
  rw [coeff_map] at hr
  change ((F (lift src₁ (scale src₁ b x))).coeff j.val).coeff (dst₁ j % 2) = _
  rw [←hr]
  exact comp_C_mul_X_coeff

/-- Apply the first-direction contraction even when it is larger than the initial
second-direction scale. This identity holds before passage to the residue. -/
theorem rescale {K : Type} [Field K] (t a b : K) (ha : a ≠ 0) (z y : Labels K)
    (hF : G₀ z = scale dst₂ t y) :
    scaledMap₂ a (scale src₂ a⁻¹ (scale src₁ b z)) =
      scale dst₂ (t/a) (scale dst₁ b y) := by
  let u := scale src₂ a⁻¹ (scale src₁ b z)
  have hf := deformation₂ a u
  unfold u at hf
  rw [compose,inv_mul_cancel₀ ha,scale_one,first_homogeneous,hF] at hf
  have hi := congrArg (scale dst₂ a⁻¹) hf.symm
  rw [compose,mul_inv_cancel₀ ha,scale_one] at hi
  refine hi.trans ?_
  funext j
  simp only [scale,div_eq_mul_inv,mul_pow]
  ring

/-- State the induced equation on the integral model with both quotient
parameters retained. Neither quotient needs to be a unit. -/
theorem residue {R K E : Type} [CommRing R] [Field K] [CommRing E]
    (i : R →+* K) (hi : Function.Injective i) (ρ : R →+* E)
    (a b c : R) (ha : ρ a = 0) (hb : ρ b = 0) (x y : Labels R)
    (he : scaledMap₂ (i a) (i ∘ x) = scale dst₂ (i c) (scale dst₁ (i b) (i ∘ y))) :
    H (ρ ∘ x) = scale dst₂ (ρ c) (scale dst₁ 0 (ρ ∘ y)) := by
  funext j
  have hj : scaledMap₂ a x j = scale dst₂ c (scale dst₁ b y) j := by
    apply hi
    unfold scaledMap₂
    rw [←Polynomial.eval_map_apply,map_family₂]
    simpa only [scaledMap₂,scale,map_mul,map_pow,Function.comp_apply] using congrFun he j
  have h := congrArg ρ hj
  unfold scaledMap₂ at h
  rw [←Polynomial.eval_map_apply,map_family₂,ha,second_special] at h
  simpa only [scale,map_mul,map_pow,Function.comp_apply,hb] using h

#print axioms first_homogeneous
#print axioms rescale
#print axioms residue
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Two native scales in the original field, chosen on the raw 31 coordinates.
A mixed pole is included in the second maximization. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (t : K) (z : Labels K)

theorem choose_second (ht : t ≠ 0) (hts : v t < 1)
    (h₂ : ∀ j, color j = 2 → v (z j) < 1) :
    ∃ a : K, a ≠ 0 ∧ v a < 1 ∧ v t ≤ v a ∧
      (∀ j, color j = 2 → v (z j) ≤ v a) ∧
      (a = t ∨ (v t < v a ∧ ∃ j, color j = 2 ∧ z j = a)) := by
  let f := fun j => if color j = 2 then z j else t
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (v ∘ f) Finset.univ_nonempty
  have hu (i) (hi : color i = 2) : v (z i) ≤ v (f j) := by
    simpa only [Function.comp_apply,f,ite_eq_left hi] using h i (Finset.mem_univ _)
  rcases le_or_gt (v (f j)) (v t) with ha|ha
  · exact ⟨t,ht,hts,le_rfl,fun i hi => (hu i hi).trans ha,Or.inl rfl⟩
  have hj : color j = 2 := by
    by_contra hn
    simp only [f,ite_eq_right hn,lt_self_iff_false] at ha
  have he : f j = z j := ite_eq_left hj
  have hne : f j ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ha
    exact (not_lt_of_ge zero_le) ha
  exact ⟨f j,hne,by rw [he]; exact h₂ j hj,ha.le,hu,Or.inr ⟨ha,j,hj,he.symm⟩⟩

theorem choose_first (w : Labels K)
    (he : ∀ j, src₁ j % 2 = 0 → v (w j) ≤ 1) (hp : ∃ j, 1 < v (w j)) :
    ∃ b : K, v b < 1 ∧ (∀ j, v (scale src₁ b w j) ≤ 1) ∧
      ∃ j, src₁ j % 2 = 1 ∧ scale src₁ b w j = 1 := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ (v ∘ w) Finset.univ_nonempty
  have hu (i) : v (w i) ≤ v (w j) := h i (Finset.mem_univ _)
  obtain ⟨i,hi⟩ := hp
  have hj := hi.trans_le (hu i)
  have hj' : src₁ j % 2 = 1 := by
    by_contra hn
    exact hj.not_ge (he j (by omega))
  have hpos := zero_lt_one.trans hj
  have hne : w j ≠ 0 := (_root_.map_ne_zero v).mp hpos.ne'
  refine ⟨(w j)⁻¹,by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hj,?_,j,hj',?_⟩
  · intro k
    by_cases h₀ : src₁ k % 2 = 0
    · rw [scale,h₀,pow_zero,mul_one]
      exact he k h₀
    rw [scale,show src₁ k%2=1 by omega,pow_one,←div_eq_mul_inv,map_div₀]
    exact (div_le_one₀ hpos).mpr (hu k)
  rw [scale,hj',pow_one,mul_inv_cancel₀ hne]

/-- If the first-even labels are integral, a pole produces an integral
double-normalization with a unit in the odd or mixed column. Either the original
parameter survives, or a unit in the second column is available as well. -/
theorem pivots (ht : t ≠ 0) (hts : v t < 1)
    (he : ∀ j, src₁ j % 2 = 0 → v (z j) ≤ 1)
    (h₂ : ∀ j, color j = 2 → v (z j) < 1) (hp : ∃ j, 1 < v (z j)) :
    ∃ a b : K, a ≠ 0 ∧ v a < 1 ∧ v b < 1 ∧ v (t/a) ≤ 1 ∧
      let u := scale src₂ a⁻¹ (scale src₁ b z)
      (∀ j, v (u j) ≤ 1) ∧ (∃ j, src₁ j % 2 = 1 ∧ u j = 1) ∧
      (t/a = 1 ∨ (v (t/a) < 1 ∧ ∃ j, color j = 2 ∧ u j = 1)) := by
  obtain ⟨a,ha,has,hta,h₂a,hsel⟩ := choose_second v t z ht hts h₂
  have hpos := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha)
  let w := scale src₂ a⁻¹ z
  have hw (j) (hj : src₁ j % 2 = 0) : v (w j) ≤ 1 := by
    have hlt := color_lt j
    unfold src₁ at hj
    rcases show color j = 0 ∨ color j = 2 by omega with h|h
    · have hr : src₂ j%2=0 := by rw [src₂,h]
      change v (scale src₂ a⁻¹ z j) ≤ 1
      rw [scale,hr,pow_zero,mul_one]
      exact he j hj
    have hr : src₂ j%2=1 := by rw [src₂,h]
    change v (scale src₂ a⁻¹ z j) ≤ 1
    rw [scale,hr,pow_one,←div_eq_mul_inv,map_div₀]
    exact (div_le_one₀ hpos).mpr (h₂a j h)
  have hw' : ∃ j, 1 < v (w j) := by
    obtain ⟨j,hj⟩ := hp
    have hz : z j = w j * a^(src₂ j%2) := by
      change z j = z j * (a⁻¹)^(src₂ j%2) * a^(src₂ j%2)
      rw [mul_assoc,←mul_pow,inv_mul_cancel₀ ha,one_pow,mul_one]
    refine ⟨j,hj.trans_le ?_⟩
    conv_lhs => rw [hz,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le has.le)
  obtain ⟨b,hb,hall,hunit⟩ := choose_first v w hw hw'
  have heq : scale src₂ a⁻¹ (scale src₁ b z) = scale src₁ b w := by
    funext j
    simp only [w,scale]
    ac_rfl
  refine ⟨a,b,ha,has,hb,by rw [map_div₀];exact (div_le_one₀ hpos).mpr hta,?_⟩
  dsimp only
  rw [heq]
  refine ⟨hall,hunit,?_⟩
  rcases hsel with rfl|⟨h,j,hj,hz⟩
  · exact Or.inl (div_self ha)
  refine Or.inr ⟨by rw [map_div₀];exact (div_lt_one₀ hpos).mpr h,j,hj,?_⟩
  have h₁ : src₁ j%2=0 := by rw [src₁,hj]
  have h₂' : src₂ j%2=1 := by rw [src₂,hj]
  unfold w
  rw [scale,h₁,pow_zero,mul_one,scale,h₂',pow_one,hz,mul_inv_cancel₀ ha]

#print axioms choose_second
#print axioms choose_first
#print axioms pivots
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Reduction in the actual valuation subring. The first slot can disappear
only if an ordinary or a mixed source coordinate remains nonzero. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)
local notation "I" => v.valuationSubring
local notation "E" => IsLocalRing.ResidueField I
local notation "ρ" => IsLocalRing.residue I

theorem normalized_residue (t : K) (z : Labels K) (y : Labels I)
    (ht : t ≠ 0) (hts : v t < 1)
    (he : ∀ j, src₁ j % 2 = 0 → v (z j) ≤ 1)
    (h₂ : ∀ j, color j = 2 → v (z j) < 1) (hp : ∃ j, 1 < v (z j))
    (hF : G₀ z = scale dst₂ t (v.valuationSubring.toSubring.subtype ∘ y)) :
    ∃ u : Labels E, (∃ j, src₁ j % 2 = 1 ∧ u j = 1) ∧
      (H u = scale dst₂ 1 (scale dst₁ 0 (ρ ∘ y)) ∨
        (H u = scale dst₂ 0 (scale dst₁ 0 (ρ ∘ y)) ∧ ∃ j, color j = 2 ∧ u j = 1)) := by
  obtain ⟨a,b,ha,ha',hb,hc,hu,h₁,hsel⟩ := pivots v t z ht hts he h₂ hp
  let A : I := ⟨a,ha'.le⟩
  let B : I := ⟨b,hb.le⟩
  let C₀ : I := ⟨t/a,hc⟩
  let w := scale src₂ a⁻¹ (scale src₁ b z)
  let W : Labels I := fun j => ⟨w j,hu j⟩
  have small (x : I) (hx : v x.val < 1) : ρ x = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact v.mem_maximalIdeal_iff.mpr hx
  have unit (j) (hj : w j = 1) : (ρ ∘ W) j = 1 := by
    have hh : W j = 1 := Subtype.ext hj
    rw [Function.comp_apply,hh,map_one]
  let i := v.valuationSubring.toSubring.subtype
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  have hW : i ∘ W = w := rfl
  have hA : i A = a := rfl
  have hB : i B = b := rfl
  have hC : i C₀ = t/a := rfl
  have hh := residue i hi ρ A B C₀ (small A ha') (small B hb) W y (by
    rw [hW,hA,hB,hC]
    exact rescale t a b ha z (i ∘ y) hF)
  obtain ⟨j,hj,hj'⟩ := h₁
  refine ⟨ρ ∘ W,⟨j,hj,unit j hj'⟩,?_⟩
  rcases hsel with h|⟨h,k,hk,hk'⟩
  · left
    rw [show C₀ = 1 from Subtype.ext h,map_one] at hh
    exact hh
  rw [small C₀ h] at hh
  exact Or.inr ⟨hh,k,hk,unit k hk'⟩

#print axioms normalized_residue
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! The terminal maximum is attained in the original field. No formal square
root of the quadratic correction is introduced. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1300000

variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] (v : Valuation K Γ) (i : R →+* K)
    (hinj : Function.Injective i) (hv : ∀ x, (∃ a, i a = x) ↔ v x ≤ 1)
local notation "ρ" => IsLocalRing.residue R

include hinj hv in
theorem residue_unit (x : R) : ρ x ≠ 0 ↔ v (i x) = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit,isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,h⟩
    have hx := (hv _).mp ⟨x,rfl⟩
    have hy := (hv _).mp ⟨y,rfl⟩
    have hxy : v (i x) * v (i y) = 1 := by rw [←map_mul,←map_mul,h,map_one,map_one]
    exact le_antisymm hx (hxy.symm.trans_le (mul_le_of_le_one_right zero_le hy))
  intro hx
  have h : v ((i x)⁻¹) ≤ 1 := by rw [map_inv₀,hx,inv_one]
  obtain ⟨y,hy⟩ := (hv _).mpr h
  have hn : i x ≠ 0 := (_root_.map_ne_zero v).mp (by rw [hx];exact one_ne_zero)
  refine ⟨y,hinj ?_⟩
  rw [map_mul,hy,mul_inv_cancel₀ hn,map_one]

theorem pick_scale (u : Fin 8 → K) (hu : u 0 ≠ 0) (e : K) :
    ∃ δ : K, δ ≠ 0 ∧ v e ≤ v δ ∧ (∀ j, v (u j) ≤ v δ) ∧
      (δ = e ∨ ∃ j, δ = u j) := by
  classical
  let s := Finset.univ.image u
  obtain ⟨δ,hδ,h⟩ := Finset.exists_max_image (insert e s) v (Finset.insert_nonempty _ _)
  have hle (j) : v (u j) ≤ v δ :=
    h (u j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hn : δ ≠ 0 := by
    intro he
    have h₀ := hle 0
    rw [he,map_zero] at h₀
    exact (_root_.map_ne_zero v).mpr hu (le_antisymm h₀ zero_le)
  refine ⟨δ,hn,h e (Finset.mem_insert_self _ _),hle,?_⟩
  rcases Finset.mem_insert.mp hδ with h|h
  · exact Or.inl h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  exact Or.inr ⟨j,hj.symm⟩

include hinj hv in
/-- The first eight coordinates have weight one. The last coordinate has
weight two. An actual nonzero residue attains its respective norm. -/
theorem normalize_max (u : Fin 8 → K) (hu : u 0 ≠ 0) (e β : K) (he : v β = v e ^ 2) :
    ∃ (δ : K) (w : Fin 8 → R) (b : R),
      δ ≠ 0 ∧ (∀ j, i (w j) = u j / δ) ∧ i b = β / δ^2 ∧
      ((∃ j, ρ (w j) ≠ 0) ∨ ρ b ≠ 0) ∧
      (∀ j, ρ (w j) ≠ 0 → v (u j) = v δ) ∧
      (ρ b ≠ 0 → v e = v δ) := by
  obtain ⟨δ,hd,hed,hud,hsel⟩ := pick_scale v u hu e
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hd)
  have hw (j) : ∃ x, i x = u j / δ :=
    (hv _).mpr (by rw [map_div₀];exact (div_le_one₀ hp).mpr (hud j))
  choose w hw using hw
  obtain ⟨b,hb⟩ := (hv (β/δ^2)).mpr (by
    rw [map_div₀,map_pow,he]
    exact (div_le_one₀ (pow_pos hp 2)).mpr (pow_le_pow_left₀ zero_le hed _))
  have hunit (j) : ρ (w j) ≠ 0 ↔ v (u j) = v δ := by
    rw [residue_unit v i hinj hv,hw,map_div₀,div_eq_one_iff_eq hp.ne']
  have hquad : ρ b ≠ 0 ↔ v e = v δ := by
    rw [residue_unit v i hinj hv,hb,map_div₀,he,map_pow,div_eq_one_iff_eq (pow_pos hp 2).ne']
    constructor
    · intro h
      exact hed.eq_or_lt.resolve_right (fun hh =>
        (pow_lt_pow_left₀ hh zero_le (by decide : 2 ≠ 0)).ne h)
    exact fun h => congrArg (fun x : Γ => x^2) h
  refine ⟨δ,w,b,hd,hw,hb,?_,fun j => (hunit j).mp,hquad.mp⟩
  rcases hsel with h|⟨j,h⟩
  · exact Or.inr (hquad.mpr (congrArg v h.symm))
  exact Or.inl ⟨j,(hunit j).mpr (congrArg v h.symm)⟩

/-- In a surviving exchanged chart, the two nonzero normalized slots have
the same valuation. This compares the parameter directly with a square in K. -/
theorem common_order (t μ e δ : K) (hμ : μ ≠ 0) (hd : δ ≠ 0)
    (hc : e = 0 ∨ e = t/μ) (hm : v μ = v δ) (he : v e = v δ) :
    v t = v μ ^ 2 := by
  rcases hc with h|h
  · rw [h,map_zero] at he
    exact ((_root_.map_ne_zero v).mpr hd he.symm).elim
  rw [h,map_div₀,←hm] at he
  exact ((div_eq_iff ((_root_.map_ne_zero v).mpr hμ)).mp he).trans (pow_two (v μ)).symm

/-- The exchange table gives |hA|=|t/μ| and |hB|=|μ|. It suffices that the
coefficient multiplying μ hA²/hB be a unit. -/
theorem exchanged_beta (t μ A B k : K) (hμ : μ ≠ 0)
    (hA : v A = v (t/μ)) (hB : v B = v μ) (hk : v k = 1) :
    v (k*μ*A^2/B) = v (t/μ)^2 := by
  rw [map_div₀,map_mul,map_mul,map_pow,hA,hB,hk,one_mul,mul_comm, mul_div_cancel_right₀]
  exact (_root_.map_ne_zero v).mpr hμ

#print axioms common_order
#print axioms exchanged_beta
#print axioms residue_unit
#print axioms pick_scale
#print axioms normalize_max
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Finset
noncomputable section

/-- Count odd weights inside an arbitrary subset, retaining a possible odd
number of individual places in each region. -/
theorem parity_count {ι : Type*} (s : Finset ι) (w : ι → ℕ) :
    (∑ i ∈ s, w i) % 2 = (s.filter fun i => w i % 2 = 1).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,filter_insert]
    by_cases ho : w i % 2 = 1
    · have hn : i ∉ s.filter (fun j => w j % 2 = 1) := fun h => hi (mem_filter.mp h).1
      rw [ite_eq_left ho,card_insert_of_notMem hn]
      omega
    rw [ite_eq_right ho]
    omega

theorem weighted_parity_count {ι : Type*} (s : Finset ι) (e f : ι → ℕ)
    (he : ∀ i ∈ s, Odd (e i)) :
    (∑ i ∈ s, e i * f i) % 2 = (s.filter fun i => f i % 2 = 1).card % 2 := by
  have h : s.filter (fun i => e i * f i % 2 = 1) = s.filter (fun i => f i % 2 = 1) := by
    ext i
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro hi
    have hne := Nat.not_even_iff_odd.mpr (he i hi)
    rw [Nat.even_iff] at hne
    have hod : e i % 2 = 1 := by omega
    rw [Nat.mul_mod,hod,one_mul,Nat.mod_mod]
  exact (parity_count s (fun i => e i * f i)).trans (congrArg (fun u : Finset ι => u.card % 2) h)

#print axioms parity_count
#print axioms weighted_parity_count
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
