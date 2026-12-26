module

public import AffineB.Map
public import AffineB.Eliminate

/-! Writing both square maps over a rational coefficient ring and recording their actual guards. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {R S : Type} [CommRing R] [CommRing S]

def params {T : Type} (w : Labels T) : Params T :=
  (fun i => w (i.castLE (by decide)),w 29,w 30)

def slots {T : Type} (x : Params T) : Labels T :=
  ![x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.1 9,x.1 10,x.1 11,x.1 12,x.1 13,
    x.1 14,x.1 15,x.1 16,x.1 17,x.1 18,x.1 19,x.1 20,x.1 21,x.1 22,x.1 23,x.1 24,x.1 25,x.1 26,x.1 27,x.1 28,x.2.1,x.2.2]

lemma params_slots {T : Type} (x : Params T) : params (slots x) = x := by
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

lemma slots_params {T : Type} (w : Labels T) : slots (params w) = w := by
  funext i
  fin_cases i <;> rfl

def source (w : Labels R) := Y (params w).1 (w 29) (w 30)

def sourceGuard (w : Labels R) := w 0*(w 1+w 2)+w 2-(2*w 0+1)*w 6-
    (w 1+w 2)*w 7+2*w 7*w 6

lemma guard_params {K : Type} [Field K] (w : Labels K) :
    sourceGuard w = pivot (params w) := rfl

lemma source_map (f : R →+* S) (w : Labels R) :
    (source w).map f = source (f ∘ w) := map_Y _ _ _ _

lemma sourceGuard_map (f : R →+* S) (w : Labels R) :
    f (sourceGuard w) = sourceGuard (f ∘ w) := by
  simp only [sourceGuard,Function.comp_apply,map_add,map_mul,map_sub,map_one,map_ofNat]

abbrev vars : Labels (MP 31) := MvPolynomial.X

def φ := values (F vars)
def ψ := values (source vars)

variable [Algebra ℚ R]

lemma vars_eval (w : Labels R) : (MvPolynomial.aeval w).toRingHom ∘ vars = w :=
  funext (fun i => MvPolynomial.aeval_X _ i)

lemma φ_eval (w : Labels R) : substitute φ w = values (F w) := by
  have e := (map_F (MvPolynomial.aeval w).toRingHom vars).trans (congrArg F (vars_eval w))
  rw [← e]
  funext i
  exact (coeff_map _ _).symm

lemma ψ_eval (w : Labels R) : substitute ψ w = values (source w) := by
  have e := (source_map (MvPolynomial.aeval w).toRingHom vars).trans (congrArg source (vars_eval w))
  rw [← e]
  funext i
  exact (coeff_map _ _).symm

lemma h_eval (w : Labels R) : MvPolynomial.aeval w (h vars) = h w :=
  (map_h (MvPolynomial.aeval w).toRingHom vars).trans (congrArg h (vars_eval w))

lemma sourceGuard_eval (w : Labels R) :
    MvPolynomial.aeval w (sourceGuard vars) = sourceGuard w :=
  (sourceGuard_map (MvPolynomial.aeval w).toRingHom vars).trans
    (congrArg sourceGuard (vars_eval w))

end
end MultiplicationBudget.AffineB
