import JetLengthFaces

namespace JetLength

open Finset
variable {K B I J : Type} [Field K] [DecidableEq I]

def step (w : B → I → K) : Module.End K (Faces B I K) where
  toFun f b S := ∑ i ∈ S, w b i * f b (S.erase i)
  map_add' f g := by
    ext b S
    simp [mul_add,sum_add_distrib]
  map_smul' r f := by
    ext b S
    simp [mul_sum, mul_left_comm]

theorem step_pure {d : ℕ} {f : Faces B I K} (h : Pure d f) (w : B → I → K) :
    Pure (d+1) (step w f) := by
  intro b S hs
  apply sum_eq_zero
  intro i hi
  have he := card_erase_add_one hi
  rw [h b (S.erase i) (by omega),mul_zero]

theorem step_starts {d : ℕ} {f : Faces B I K} (h : Starts d f) (w : B → I → K) :
    Starts (d+1) (step w f) := by
  intro b S hs
  apply sum_eq_zero
  intro i hi
  have he := card_erase_add_one hi
  rw [h b (S.erase i) (by omega),mul_zero]

theorem step_part (w : B → I → K) (d : ℕ) (f : Faces B I K) :
    part (d+1) (step w f) = step w (part d f) := by
  ext b S
  by_cases h : S.card = d+1
  · simp only [part, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    apply sum_congr rfl
    intro i hi
    have he := card_erase_add_one hi
    simp [show (S.erase i).card = d by omega]
  have hp : Pure d (part d f) := by
    intro e T ht
    simp [part,ht]
  rw [step_pure hp w b S h]
  simp [part,h]

end JetLength
