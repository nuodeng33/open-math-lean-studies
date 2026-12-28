module

public import AffineB.Universal

/-! A single rational open on the target keeps both pivots nonzero at all preimages. No condition is imposed on a special fiber at a reflection. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

lemma h_nonzero : h vars ≠ 0 := by
  let w : Labels ℚ := fun i => if i = 29 then 1 else 0
  intro he
  have ht := h_eval w
  rw [he,map_zero] at ht
  norm_num [h,w] at ht

lemma sourceGuard_nonzero : sourceGuard vars ≠ 0 := by
  let w : Labels ℚ := fun i => if i = 2 then 1 else 0
  intro he
  have ht := sourceGuard_eval w
  rw [he,map_zero] at ht
  norm_num [sourceGuard,w] at ht

variable {R : Type} [CommRing R]

lemma values_target (y : Labels R) : values (NormalB.target y) = y := by
  funext i
  have h₁ : ¬ i.val = 32 := by omega
  simp only [values,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,h₁,ite_false,zero_add]

structure Clear (y : Labels R) : Prop where
  flag : ∀ w : Labels R, F w = NormalB.target y → h w ≠ 0
  raw : ∀ w : Labels R, source w = NormalB.target y → sourceGuard w ≠ 0

theorem clear_open :
    ∃ p : MP 31, p ≠ 0 ∧ ∀ {S : Type} [CommRing S] [Algebra ℚ S] (y : Labels S),
      MvPolynomial.aeval y p ≠ 0 → Clear y := by
  obtain ⟨q,hq,hφ⟩ := avoid φ h_nonzero
  obtain ⟨r,hr,hψ⟩ := avoid ψ sourceGuard_nonzero
  refine ⟨q*r,mul_ne_zero hq hr,?_⟩
  intro S _ _ y hy
  rw [map_mul] at hy
  constructor
  · intro w hw
    rw [← h_eval]
    apply hφ
    rw [φ_eval,hw,values_target]
    exact left_ne_zero_of_mul hy
  · intro w hw
    rw [← sourceGuard_eval]
    apply hψ
    rw [ψ_eval,hw,values_target]
    exact right_ne_zero_of_mul hy

end
end MultiplicationBudget.AffineB
