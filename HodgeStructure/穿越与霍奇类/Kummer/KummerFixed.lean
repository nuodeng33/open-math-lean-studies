import KummerTable
import Mathlib.Data.Fintype.Prod

namespace CurveLift

theorem fixedWeight :
    let v := (twist (-24) (1/2) (-1/5) fullRow).pt / fullRow.rk
    v = -51/50 ∧ -(2+2*v) = 1/25 ∧ -(90^2)*(2+2*v) = 324 := by
  have hr : (raw 128 (-24) (-24)).rk = 1280 := by
    exact show fullRow.rk = 1280 by linarith only [finalWeights.1]
  dsimp only [fullRow]
  rw [centered]
  norm_num [hr]

def contract (v : ℚ) := -(2+2*((twist v (1/2) (-1/5) fullRow).pt / fullRow.rk))

theorem exactPrice (v : ℚ) : contract v = 1+v/25 := by
  have hr : fullRow.rk = 1280 := by linarith only [finalWeights.1]
  unfold contract
  unfold fullRow at *
  rw [centered,hr]
  norm_num
  ring

theorem matchIff (v : ℚ) : contract v = 1/25 ↔ v = -24 := by
  rw [exactPrice]
  constructor <;> intro e <;> linarith

theorem oldPrice : (1/25)/contract (-8) = 1/17 ∧ (1/25)/contract (-16) = 1/9 := by
  rw [exactPrice,exactPrice]
  norm_num

/-- Count hyperplanes by attaching to each bad hyperplane an unoriented
root and one of at most three incidences of the corresponding plane. -/
theorem atLeastSix (bad : Finset (Fin 15)) (w : ↥bad → Test)
    (h : ∀ i, (w i).Short) (inc : ↥bad → Fin 3)
    (glue : ∀ i j, inc i = inc j →
      ((w i).r = (w j).r ∧ (w i).z = (w j).z) ∨
      ((w i).r = -(w j).r ∧ (w i).z = -(w j).z) → i = j) :
    bad.card + 6 ≤ 15 := by
  let f : ↥bad → Fin 3 × Fin 3 := fun i => ((w i).dir, inc i)
  have inj : Function.Injective f := by
    intro i j e
    exact glue i j (congrArg Prod.snd e)
      (sameDir _ _ (h i) (h j) (congrArg Prod.fst e))
  have he := Fintype.card_le_of_injective f inj
  simp at he
  omega

end CurveLift
