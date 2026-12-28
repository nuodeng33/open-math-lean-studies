module

public import StagesB.Naturality
public import OrderedB.Generic

/-! The polynomial families agree with the initial maps at zero and are
obtained from their predecessors by invertible scalings at units. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1300000

variable {R : Type} [CommRing R]

def scale (c : Level) (t : R) (x : Labels R) : Labels R :=
  fun j => x j * t^(c j % 2)

def scaledMap₁ (t : R) (x : Labels R) : Labels R :=
  fun j => (family₁ x j).eval t

def scaledMap₂ (t : R) (x : Labels R) : Labels R :=
  fun j => (family₂ x j).eval t

lemma eval_lift (c : Level) (t : R) (x : Labels R) : evalRingHom t ∘ lift c x = scale c t x := by
  funext j
  simp [lift,scale]

theorem deformation₁ (t : R) (x : Labels R) :
    values (F (scale src₁ t x)) = scale dst₁ t (scaledMap₁ t x) := by
  have he := map_F (evalRingHom t) (lift src₁ x)
  rw [eval_lift] at he
  funext j
  have h := strip_eval (raw_zero x j) t
  rw [← he,values,coeff_map,coe_evalRingHom,scale,scaledMap₁,mul_comm]
  exact h.symm

theorem deformation₂ (t : R) (x : Labels R) :
    G₀ (scale src₂ t x) = scale dst₂ t (scaledMap₂ t x) := by
  have he := map_G (evalRingHom t) (lift src₂ x)
  rw [eval_lift] at he
  funext j
  have h := strip_eval (j := dst₂ j) (p := G₀ (lift src₂ x) j) (second_zero (support x j)) t
  rw [←he,Function.comp_apply,coe_evalRingHom,scale,scaledMap₂,mul_comm]
  exact h.symm

theorem at_zero₁ : scaledMap₁ (0:R) = G₀ := funext fun x => funext (first_special x)
theorem at_zero₂ : scaledMap₂ (0:R) = H := funext fun x => funext (second_special x)

lemma compose (c : Level) (t s : R) (x : Labels R) :
    scale c s (scale c t x) = scale c (t*s) x := by
  funext j
  simp only [scale,mul_pow,mul_assoc]

lemma scale_one (c : Level) (x : Labels R) : scale c 1 x = x := by
  funext j
  rw [scale,one_pow,mul_one]

theorem at_one₁ (x : Labels R) : scaledMap₁ 1 x = values (F x) := by
  simpa only [scale_one] using (deformation₁ 1 x).symm

theorem at_one₂ (x : Labels R) : scaledMap₂ 1 x = G₀ x := by
  simpa only [scale_one] using (deformation₂ 1 x).symm

def change (c : Level) (t : Rˣ) : Labels R ≃ Labels R where
  toFun := scale c t.val
  invFun := scale c (↑(t⁻¹) : R)
  left_inv x := by rw [compose,t.mul_inv,scale_one]
  right_inv x := by rw [compose,t.inv_mul,scale_one]

def Points (f : Labels R → Labels R) (y : Labels R) := {x // f x = y}

def transport {f g : Labels R → Labels R} {a b : Level} (u : Rˣ)
    (h : ∀ x, f (scale a u.val x) = scale b u.val (g x)) (y : Labels R) :
    Points g y ≃ Points f (scale b u.val y) := by
  apply Equiv.subtypeEquiv (change a u)
  intro x
  change g x = y ↔ f (scale a u.val x) = scale b u.val y
  rw [h]
  exact (change b u).injective.eq_iff.symm

def generic₁ (u : Rˣ) (y : Labels R) :
    Points (scaledMap₁ u.val) y ≃ Points (fun x => values (F x)) (scale dst₁ u.val y) :=
  transport (a := src₁) u (deformation₁ u.val) y

def generic₂ (u : Rˣ) (y : Labels R) :
    Points (scaledMap₂ u.val) y ≃ Points G₀ (scale dst₂ u.val y) :=
  transport (a := src₂) u (deformation₂ u.val) y

end
end MultiplicationBudget.StagesB
