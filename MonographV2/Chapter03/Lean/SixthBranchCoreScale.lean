import SixthBranchPolynomial
import Mathlib.Algebra.BigOperators.Fin

/-! Exact change of weights of a polynomial. The support lower bound is
the only division test. No assertion about a punctured solution enters. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
variable {K E A : Type} [Field K] [Field E] [CommRing A]
abbrev Index := Fin 12 →₀ ℕ
abbrev Row (K : Type) [CommRing K] := MvPolynomial (Fin 12) K

def level (w : Column ℕ) (d : Index) := ∑ j : Fin 11, w j*d j.castSucc
def total (w : Column ℕ) (d : Index) := level w d+d 11

def raised (w : Column ℕ) (t : A) (x : Column A) : Column A := fun i => t^w i*x i
def part (d : Index) (x : Column A) := ∏ j : Fin 11, x j ^ d j.castSucc

theorem part_map {B : Type} [CommRing B] (f : A →+* B) (d : Index) (x : Column A) :
    f (part d x)=part d (f ∘ x) := by simp [part]

theorem part_raised (w : Column ℕ) (t : A) (x : Column A) (d : Index) :
    part d (raised w t x)=t^(level w d)*part d x := by
  simp only [part,raised,mul_pow,←pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,level]

theorem evaluate (p : Row K) (f : K →+* A) (x : Column A) (t : A) :
    eval₂Hom f (fill x t) p = ∑ d ∈ p.support, f (p.coeff d)*part d x*t^d 11 := by
  change p.eval₂ f _=_
  rw [eval₂_eq']
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Fin.prod_univ_castSucc,←mul_assoc]
  simp only [fill,Fin.lastCases_castSucc,Fin.lastCases_last,part]
  rfl

theorem evaluate_raised (p : Row K) (f : K →+* A) (w : Column ℕ) (x : Column A) (t : A) :
    eval₂Hom f (fill (raised w t x) t) p =
      ∑ d ∈ p.support, f (p.coeff d)*part d x*t^(total w d) := by
  rw [evaluate]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [part_raised,total,pow_add]
  ring

def lower (p : Block K) (w k : Column ℕ) := ∀ i, ∀ d ∈ (p i).support, k i ≤ total w d

def transform (p : Block K) (w k : Column ℕ) : Block K := fun i =>
  ∑ d ∈ (p i).support, C ((p i).coeff d)*part d (X ∘ Fin.castSucc)*X 11^(total w d-k i)

theorem transform_value (p : Block K) (γ : K →+* E) (w k : Column ℕ) (x : Column E) (t : E)
    (i : Fin 11) :
    atPoint (transform p w k) γ x t i =
      ∑ d ∈ (p i).support, γ ((p i).coeff d)*part d x*t^(total w d-k i) := by
  unfold atPoint transform
  rw [map_sum]
  have h : (eval₂Hom γ (fill x t)) ∘ (X ∘ Fin.castSucc)=x := by
    funext j
    simp [fill]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_mul,map_mul,map_pow,part_map,h,eval₂Hom_C,eval₂Hom_X']
  rfl

theorem decompose {p : Block K} {w k : Column ℕ} (bound : lower p w k)
    (γ : K →+* E) (x : Column E) (t : E) (i : Fin 11) :
    atPoint p γ (raised w t x) t i=t^k i*atPoint (transform p w k) γ x t i := by
  rw [transform_value,Finset.mul_sum]
  unfold atPoint
  rw [evaluate_raised]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have h : t^k i*t^(total w d-k i)=t^(total w d) := by rw [←pow_add,Nat.add_sub_of_le (bound i d hd)]
  rw [←h]
  ring

def shift {A : Type} [CommRing A] (a b : A) (x : Column A) (z : A) : Column A :=
  fun i => if i=0 then a*z+x i else if i=6 then b*z+x i else x i

def translated (p : Block K) (a b : K) : Block K :=
  atPoint p C (shift (C a) (C b) (X ∘ Fin.castSucc) (X 11)) (X 11)

theorem translated_value (p : Block K) (γ : K →+* E) (a b : K) (x : Column E) (t : E)
    (i : Fin 11) : atPoint (translated p a b) γ x t i =
      atPoint p γ (shift (γ a) (γ b) x t) t i := by
  unfold translated
  change eval₂Hom _ _ (atPoint p C _ _ i)=_
  rw [atPoint_map]
  have c : (eval₂Hom γ (fill x t)).comp C=γ := by ext r;simp
  have h : (eval₂Hom γ (fill x t)) ∘
      shift (C a) (C b) (X ∘ Fin.castSucc) (X 11) = shift (γ a) (γ b) x t := by
    funext j
    have last : eval₂Hom γ (fill x t) (X 11)=t := (eval₂Hom_X' _ _ _).trans rfl
    have side : eval₂Hom γ (fill x t) (X j.castSucc)=x j := by rw [eval₂Hom_X',fill,Fin.lastCases_castSucc]
    simp only [Function.comp_apply,shift]
    split_ifs <;> simp only [map_add,map_mul,eval₂Hom_C,last,side]
  rw [c,h,eval₂Hom_X']
  rfl

#print axioms evaluate
#print axioms transform_value
#print axioms decompose
#print axioms translated_value
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
