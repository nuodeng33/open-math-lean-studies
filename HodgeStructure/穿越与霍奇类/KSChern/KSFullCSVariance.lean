import KSFullCSReadout

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy
variable {G : Deck N} {A : Forms N}

theorem readUnit (X : M ℝ) (i j : C) : read₂ X (e i) (e j) = X i j := by
  simp [read₂,e,Matrix.mulVec,dotProduct,Pi.single_apply]

theorem readTurn (J X : M ℝ) (i j : C) :
    read₂ X (Je J i) (Je J j) = turn J X i j := by
  rw [Je,Je,evaluate₂,readUnit,turn]

theorem readLeft (J X : M ℝ) (i j : C) :
    read₂ X (Je J i) (e j) = (J*X) i j := by
  rw [←readUnit (J*X) i j,Je,read₂,read₂,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem readRight (J X : M ℝ) (i j : C) :
    read₂ X (e i) (Je J j) = (X*Jᵀ) i j := by
  rw [←readUnit (X*Jᵀ) i j,Je,read₂,read₂,Matrix.mulVec_mulVec]

theorem readParts (a : Descends G A) (J : M ℝ) (i j : C) (x : V) :
    first ((mixed a.smoothness J i j).val x) = (partF a.smoothness J i j).val x ∧
    second ((mixed a.smoothness J i j).val x) = (partG a.smoothness J i j).val x := by
  have p : ((partF a.smoothness J i j).val x)ᴴ = -(partF a.smoothness J i j).val x := by
    change (field A (e i) (e j) x - field A (Je J i) (Je J j) x)ᴴ = -(_ - _)
    rw [Matrix.conjTranspose_sub,fieldSkew a.smoothness a.metric,
      fieldSkew a.smoothness a.metric,neg_sub_neg,neg_sub]
    rfl
  have q : ((partG a.smoothness J i j).val x)ᴴ = -(partG a.smoothness J i j).val x := by
    change (field A (Je J i) (e j) x + field A (e i) (Je J j) x)ᴴ = -(_ + _)
    rw [Matrix.conjTranspose_add,fieldSkew a.smoothness a.metric,
      fieldSkew a.smoothness a.metric,neg_add]
    rfl
  exact ⟨firstRead p q,secondRead p q⟩

theorem actualSymbol (a : Descends G A) (J : M ℝ) (t : T C) (i : Colour N) :
    symbol N (bar a.smoothness J * bar a.smoothness J) t i = antiPart J (colours A t i) := by
  refine Prod.ext ?_ ?_
  · ext j k
    change component i (first ((readSquare (bar a.smoothness J * bar a.smoothness J) j k).val (chosen t))) =
      forms A (chosen t) i j k - turn J (forms A (chosen t) i) j k
    rw [readBar,(readParts a J j k (chosen t)).1,←readTurn,entry,
       componentRead a.smoothness]
    exact map_sub _ _ _
  ext j k
  change component i (second ((readSquare (bar a.smoothness J * bar a.smoothness J) j k).val (chosen t))) =
     (J * forms A (chosen t) i) j k + (forms A (chosen t) i * Jᵀ) j k
  rw [readBar,(readParts a J j k (chosen t)).2,←readLeft,←readRight,
     componentRead a.smoothness,componentRead a.smoothness]
  exact map_add _ _ _

end
end KSChern
