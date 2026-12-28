module

public import NormalB.Transport

/-! A rational principal open of the 33-label space cuts a nonempty translated and scaled centered slice. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [CharZero K]

open MvPolynomial

def liftMap (h c : ℚ) : Slots (MP 31) :=
  vec ((MvPolynomial.C c : MP 31) • taylor (MvPolynomial.C h)
    (target (MvPolynomial.X : Labels (MP 31))))

def restrict (h c : ℚ) (p : MP 33) : MP 31 := aeval (liftMap h c) p

lemma lift_compat (h c : ℚ) (x : Labels K) (i : Fin 33) :
    MvPolynomial.aeval x (liftMap h c i) = vec (expand (h : K) (c : K) x) i := by
  let f := (MvPolynomial.aeval x : MP 31 →ₐ[ℚ] K).toRingHom
  have hx : f ∘ (MvPolynomial.X : Labels (MP 31)) = x := funext fun j => MvPolynomial.aeval_X x j
  have hc (q : ℚ) : f (MvPolynomial.C q) = (q : K) := by
    change MvPolynomial.aeval x (MvPolynomial.C q) = _
    rw [MvPolynomial.aeval_C]
    exact map_ratCast (algebraMap ℚ K) q |>.trans (by simp)
  unfold liftMap vec
  change f (((MvPolynomial.C c : MP 31) • taylor (MvPolynomial.C h)
    (target (MvPolynomial.X : Labels (MP 31)))).coeff i.val) = _
  rw [← Polynomial.coeff_map,Polynomial.map_smul,Polynomial.map_taylor,target_map,hx,hc,hc]
  rfl

lemma restrict_eval (h c : ℚ) (p : MP 33) (x : Labels K) :
    aeval x (restrict h c p) = aeval (vec (expand (h:K) (c:K) x)) p := by
  rw [restrict,MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f : Slots K => aeval f p) (funext (lift_compat h c x))

lemma rational_label {p : MP 33} (hp : p ≠ 0) :
    ∃ x : Slots ℚ, x 32 ≠ 0 ∧ aeval x p ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hp (MvPolynomial.X_ne_zero (R := ℚ) (32 : Fin 33))
  apply MvPolynomial.funext
  intro x
  rw [map_mul,MvPolynomial.eval_X,map_zero]
  by_cases hz : x 32 = 0
  · exact mul_eq_zero.mpr (.inr hz)
  have he := h x hz
  rw [MvPolynomial.aeval_eq_eval] at he
  rw [he,zero_mul]

theorem rational_slice {p : MP 33} (hp : p ≠ 0) :
    ∃ h c : ℚ, c ≠ 0 ∧ restrict h c p ≠ 0 := by
  obtain ⟨x,hc,hx⟩ := rational_label hp
  let Y := series x
  have ht : Y.coeff 32 ≠ 0 := by rw [show Y.coeff 32 = x 32 from series_get x 32];exact hc
  let h := -offset Y
  let u := values (normalized Y)
  have hv : vec (expand h (Y.coeff 32) u) = x := by
    rw [expand,show target u = normalized Y from centered_series
      (normalized_centered (series_degree x) ht),undo ht,vec_series]
  refine ⟨h,Y.coeff 32,ht,?_⟩
  intro e
  apply hx
  have eq := restrict_eval h (Y.coeff 32) p u
  rw [e,map_zero,Rat.cast_id,Rat.cast_id,hv] at eq
  exact eq.symm

end
end MultiplicationBudget.NormalB
