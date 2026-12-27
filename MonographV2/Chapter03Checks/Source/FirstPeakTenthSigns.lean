import FirstPeakDiscriminant
import PencilTwist.NormPair

/-! All three signs on the tenth head follow from binary norms on the original odd place. No ordering is imposed on a geometric extension. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
theorem oddNorm {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E]
    (h : Odd (Module.finrank ℚ E)) (a b : E) (n : ℕ) (hn : 0<n) :
    a^2+3*b^2+n≠0 := by
  intro e
  obtain ⟨u,v,q⟩ := norm_pair E (-3:ℚ) a b
  have eq : a^2-(-3:ℚ) • b^2=algebraMap ℚ E (-(n:ℚ)) := by
    rw [Algebra.smul_def,map_neg,map_ofNat,map_neg,map_natCast]
    linear_combination e
  rw [eq,Algebra.norm_algebraMap] at q
  have neg : (-(n:ℚ))^Module.finrank ℚ E<0 :=
    h.pow_neg (neg_lt_zero.mpr (by exact_mod_cast hn))
  rw [q] at neg
  exact neg.not_ge (by nlinarith only [sq_nonneg u,sq_nonneg v])

theorem normAt (q : FirstPlaces) (hf : Odd (firstInertia q)) (a b : peakK q)
    (n : ℕ) (hn : 0<n) : a^2+3*b^2+n≠0 := by
  intro e
  obtain ⟨hy,h⟩ := odd_labels q hf
  let f : Unit → MvPolynomial (Fin 2) ℚ := fun _ =>
    MvPolynomial.X 0^2+3*MvPolynomial.X 1^2+(n : MvPolynomial (Fin 2) ℚ)
  have fx : ∀ i, MvPolynomial.aeval ![a,b] (f i)=0 := by
    intro i
    simp only [f,map_add,map_mul,map_natCast,map_ofNat,map_pow,MvPolynomial.aeval_X]
    exact e
  obtain ⟨p,hp,o,x,hx,_⟩ := specialize_independent_labels (peakY q) hy h f
    (fun _ : Empty => 0) ![a,b] fx (fun i => i.elim)
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let _ : FiniteDimensional ℚ (AdjoinRoot p) := .of_finrank_pos o.pos
  let _ : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap ℚ (AdjoinRoot p)).injective
  apply oddNorm o (x 0) (x 1) n hn
  simpa only [f,map_add,map_mul,map_natCast,map_ofNat,map_pow,MvPolynomial.aeval_X] using hx ()

def Signs {F : Type} [Field F] (d x : F) : Prop :=
  45*d^2-30*d+47≠0 ∧ 15*d^2-3*d+4≠0 ∧
    30*d^2+30*d*x-6*d+10*x^2-3*x+8≠0

theorem signsAt (q : FirstPlaces) (hf : Odd (firstInertia q)) (d x : peakK q) : Signs d x := by
  constructor
  · intro e
    apply normAt q hf (15*d-5) 0 210 (by decide)
    norm_num
    linear_combination 5*e
  constructor
  · intro e
    apply normAt q hf (30*d-3) 0 231 (by decide)
    norm_num
    linear_combination 60*e
  intro e
  apply normAt q hf (5*x) (10*d+5*x-1) 77 (by decide)
  norm_num
  linear_combination 10*e

theorem joint {K : Type} [Field K] [CharZero K] {p j g u : K}
    (hg : g= -8*u/9) (hj : j-p= -8*g/3) (hm : j+p/2=5*u/2)
    (z : p=0 ∨ j=0) : u=0 ∧ g=0 ∧ p=0 ∧ j=0 := by
  have hp : 81*p=7*u := by linear_combination 144*hg-54*hj+54*hm
  have hi : 81*j=199*u := by linear_combination -72*hg+27*hj+54*hm
  have h : u=0 := by
    rcases z with z|z
    · linear_combination (81*z-hp)/7
    linear_combination (81*z-hi)/199
  exact ⟨h,by rw [hg,h];ring,by linear_combination (hp+7*h)/81,
    by linear_combination (hi+199*h)/81⟩

#print axioms oddNorm
#print axioms normAt
#print axioms signsAt
#print axioms joint
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
