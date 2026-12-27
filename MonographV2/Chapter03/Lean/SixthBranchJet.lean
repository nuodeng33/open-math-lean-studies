import SixthBranchCoreScale
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! It suffices to test the first few coefficients of a single-variable
polynomial. Distinct source monomials of the same weight stay distinct
after retaining all eleven slots as variables. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

abbrev Plane (K : Type) [CommRing K] := MvPolynomial (Fin 11) K
def drop (d : Index) : Fin 11 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : Fin 11 => d j.castSucc)

theorem reconstruct (w : Column ℕ) {d e : Index} (h : drop d=drop e)
    (eq : total w d=total w e) : d=e := by
  have a (j : Fin 11) : d j.castSucc=e j.castSucc := DFunLike.congr_fun h j
  have b : level w d=level w e := by unfold level;simp only [a]
  unfold total at eq
  rw [b] at eq
  ext i
  refine Fin.lastCases ?_ (fun j => a j) i
  exact Nat.add_left_cancel eq

theorem term (a : K) (d : Index) :
    C a*part d X=monomial (drop d) a := by
  rw [monomial_eq,Finsupp.prod_pow]
  rfl

def jet (p : Row K) (w : Column ℕ) (r : K) : Polynomial (Plane K) :=
  eval₂Hom (Polynomial.C.comp (C : K →+* Plane K))
    (fill (raised w (Polynomial.X : Polynomial (Plane K)) (Polynomial.C ∘ (X : Column (Plane K))))
      (Polynomial.C (C r)*Polynomial.X)) p

theorem jet_expansion (p : Row K) (w : Column ℕ) (r : K) :
    jet p w r = ∑ d ∈ p.support,
      Polynomial.C (C (p.coeff d)*part d X*C r^d 11)*Polynomial.X^total w d := by
  rw [jet,evaluate]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [part_raised,←part_map Polynomial.C,mul_pow,total,pow_add,RingHom.comp_apply,
    map_mul,map_mul,map_pow]
  ring

theorem jet_coeff (p : Row K) (w : Column ℕ) (r : K) (n : ℕ) :
    (jet p w r).coeff n=∑ d ∈ p.support,
      if total w d=n then C (p.coeff d)*part d X*C r^d 11 else 0 := by
  rw [jet_expansion,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro d _
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem jet_monomials (p : Row K) (w : Column ℕ) (n : ℕ) :
    (jet p w 1).coeff n=∑ d ∈ p.support,
      if total w d=n then monomial (drop d) (p.coeff d) else 0 := by
  rw [jet_coeff]
  simp only [map_one,one_pow,mul_one,term]

theorem survives (p : Row K) (w : Column ℕ) (d : Index) (hd : d ∈ p.support) :
    ((jet p w 1).coeff (total w d)).coeff (drop d)=p.coeff d := by
  rw [jet_monomials,coeff_sum,Finset.sum_eq_single_of_mem d hd]
  · simp
  · intro e _ en
    by_cases he : total w e=total w d
    · rw [ite_eq_left he,coeff_monomial,ite_eq_right (fun h => en (reconstruct w h.symm he))]
    · simp [he]

def below (p : Block K) (w k : Column ℕ) :=
  ∀ i, ∀ n<k i, (jet (p i) w 1).coeff n=0

theorem lower_of_below {p : Block K} {w k : Column ℕ} (test : below p w k) : lower p w k := by
  intro i d hd
  by_contra! h
  have a := survives (p i) w d hd
  rw [test i _ h] at a
  change 0=(p i).coeff d at a
  exact (mem_support_iff.mp hd) a.symm

theorem first_jet {p : Block K} {w k : Column ℕ} (b : lower p w k) (i : Fin 11) :
    atZero (transform p w k) i=(jet (p i) w 1).coeff (k i) := by
  rw [jet_coeff,atZero,atPoint,transform,map_sum]
  let φ : Row K →+* Plane K := eval₂Hom C (fill X 0)
  have e : φ ∘ (X ∘ Fin.castSucc)=X := by funext j;simp [φ,fill]
  have z : φ (X 11)=0 := (eval₂Hom_X' _ _ _).trans rfl
  refine Finset.sum_congr rfl (fun d hd => ?_)
  change φ _=_
  rw [map_mul,map_mul,map_pow,z,part_map,e,show φ (C ((p i).coeff d))=C ((p i).coeff d)
    from eval₂Hom_C _ _ _,map_one,one_pow,mul_one]
  by_cases h : total w d=k i
  · rw [ite_eq_left h,h,Nat.sub_self,pow_zero,mul_one]
  · rw [ite_eq_right h,zero_pow (by have := b i d hd;omega),mul_zero]

#print axioms jet_expansion
#print axioms survives
#print axioms lower_of_below
#print axioms first_jet
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
