import PertEnclosure
import PertBridge
namespace Perturbed.Five
open Perturbed.Interval Perturbed.Separator Perturbed.Bridge StructureCompetition.SevenMarks
def lefts : List ℤ := [-60000000537740645720553478247941285716802833310242936666922280939497707, -11999999992423711678584201608947556624581685995946853201959880076453636, -9999999969370356821153435752014127300237766088503295213957953202554182, -4000000122168333566726938876087614562567113855109249555261134854759639, -2857142763735469355272830410443355536819402179480241385707667291054400, 3999999830854855325837921911147801287959040523710216976950257432734359, 6666666951570460136563049876082054565770517664443329453116627767091970]
def scale : ℚ := 10^70
def lo (i : Fin 7) : ℚ := (lefts.getD i.val 0:ℚ)/scale
def hi (i : Fin 7) : ℚ := lo i+1/scale
def rootBox (i : Fin 7) : Ball := ⟨(lo i+hi i)/2,(hi i-lo i)/2⟩
theorem order (i : Fin 7) : lo i < hi i := by revert i;decide +kernel
theorem separated (i : Fin 6) : hi i.castSucc < lo i.succ := by revert i;decide +kernel
set_option maxRecDepth 18000 in
theorem sign (i : Fin 7) : hor cR (lo i)* hor cR (hi i)<0 := by
  fin_cases i <;> decide +kernel
noncomputable section
theorem exist_all_roots : ∃ f : Fin 7 → ℝ, StrictMono f ∧
    (∀ i, Example.R true (f i)=0) ∧ ∀ i,(rootBox i).holds (f i) := by
  have one (i : Fin 7) : ∃ x ∈ Set.Ioo (lo i:ℝ) (hi i:ℝ), Example.R true x=0 := by
    have s : (↑(hor cR (lo i):ℚ):ℝ)*(↑(hor cR (hi i):ℚ):ℝ)<0 := by exact_mod_cast sign i
    have h (a:ℚ) : (↑(hor cR a:ℚ):ℝ) = scaleR * Example.R true (a:ℝ) :=
      (map_hor (Rat.castHom ℝ) cR a).trans (R_identity _)
    rw [h,h] at s
    have pos : 0<scaleR := by norm_num [scaleR]
    have sp : Example.R true (lo i:ℝ)*Example.R true (hi i:ℝ)<0 := by
      rw [show scaleR*Example.R true (lo i:ℝ)*(scaleR*Example.R true (hi i:ℝ)) =
            (scaleR*scaleR)*(Example.R true (lo i:ℝ)*Example.R true (hi i:ℝ)) by ring] at s
      exact neg_of_mul_neg_right s (by positivity)
    have ord : (lo i:ℝ) ≤ (hi i:ℝ) := by exact_mod_cast (order i).le
    rcases mul_neg_iff.mp sp with q|q
    · exact intermediate_value_Ioo' ord (Example.continuous_R true).continuousOn
           (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨q.2,q.1⟩)
    exact intermediate_value_Ioo ord (Example.continuous_R true).continuousOn
           (show (0:ℝ) ∈ Set.Ioo _ _ from q)
  choose f hf he using one
  refine ⟨f,?_,he,?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact (hf i.castSucc).2.trans ((by exact_mod_cast separated i :
      (hi i.castSucc:ℝ)<(lo i.succ:ℝ)).trans (hf i.succ).1)
  · intro i
    rcases hf i with ⟨hl,hr⟩
    unfold Ball.holds rootBox
    push_cast
    apply abs_le.mpr
    constructor <;> linarith
end
end Perturbed.Five
