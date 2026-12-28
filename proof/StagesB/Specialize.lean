module

public import StagesB.Equivariance
public import StagesB.Family

/-! Apply both sign reversals to the actual affine map F. The second
coefficient is extracted only after the first shift, so the mixed term survives. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 48000

abbrev Level := Fin 31 → ℕ

def src₁ : Level := fun i => color i
def src₂ : Level := fun i => color i / 2
def dst₁ : Level := fun j => j.val
def dst₂ : Level := fun j => j.val / 2

variable {R : Type} [CommRing R] (x : Labels R)

def lift (c : Level) (x : Labels R) : Labels R[X] := fun i => C (x i) * X^(c i%2)
def weighted : Labels (Two R) := lift src₁ (lift src₂ x)

lemma aligned : Aligned (weights R) (weighted x) := by
  intro i
  exact supported_single (x i) (color i%2) ((color i/2)%2) (color i) (by omega)

def rawTwo (j : Fin 31) : Two R := (F (weighted x)).coeff j.val
def rawOne (j : Fin 31) : R[X] := (F (lift src₁ x)).coeff j.val

theorem support (j : Fin 31) : Supported j.val (rawTwo x j) :=
  good_F (weights R) (aligned x) j.val

def G₀ : Labels R := fun j => (rawOne x j).coeff (dst₁ j % 2)
def H : Labels R := fun j => (G₀ (lift src₂ x) j).coeff (dst₂ j % 2)
def family₁ : Labels R[X] := fun j => strip (dst₁ j) (rawOne x j)
def family₂ : Labels R[X] := fun j => strip (dst₂ j) (G₀ (lift src₂ x) j)

lemma mixed (j : Fin 31) :
    H x j = ((rawTwo x j).coeff (j.val%2)).coeff ((j.val/2)%2) := rfl

lemma exact₂ (j : Fin 31) :
    X^(dst₂ j % 2) * family₂ x j = G₀ (lift src₂ x) j :=
  strip_exact (j := dst₂ j) (second_zero (support x j))

lemma raw_coeff_zero (j : Fin 31) (a : ℕ) (he : a%2 ≠ j.val%2) :
    (rawOne x j).coeff a = 0 := by
  have hh : (rawTwo x j).coeff a = 0 := by
    ext b
    rw [coeff_zero]
    exact odd_support (support x j) a b he
  let f := (evalRingHom (1:R))
  have heval : f ∘ lift src₂ x = x := by
    funext i
    simp [f,lift]
  have ha : (mapRingHom f) ∘ weighted x = lift src₁ x := by
    funext i
    have e := congrFun heval i
    simp only [Function.comp_apply] at e
    rw [Function.comp_apply,weighted,lift,coe_mapRingHom,Polynomial.map_mul,map_C,
      Polynomial.map_pow,map_X,e]
    rfl
  have ht : (rawTwo x j).map f = rawOne x j := by
    have hi := congrArg (fun p : (R[X])[X] => p.coeff j.val) (map_F (mapRingHom f) (weighted x))
    rw [ha] at hi
    simp only [coeff_map,coe_mapRingHom] at hi
    exact hi
  rw [←ht,coeff_map,hh,map_zero]

lemma raw_zero (j : Fin 31) (he : dst₁ j%2 = 1) :
    (rawOne x j).coeff 0 = 0 := raw_coeff_zero x j 0 (by unfold dst₁ at he; omega)

lemma exact₁ (j : Fin 31) :
    X^(dst₁ j % 2) * family₁ x j = rawOne x j :=
  strip_exact (raw_zero x j)

theorem first_special (j : Fin 31) : (family₁ x j).eval 0 = G₀ x j :=
  strip_zero _ _

theorem second_special (j : Fin 31) : (family₂ x j).eval 0 = H x j :=
  strip_zero _ _

end
end MultiplicationBudget.StagesB
