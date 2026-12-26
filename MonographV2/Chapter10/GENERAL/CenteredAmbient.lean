import CenteredAgree
import SlotSplit
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def centeredAmbientCompile (m:ℕ) (x:ChartAmbient m) : ChartAmbient m :=
  ((fun k => (packedData m x.1).compile m k.val),x.2)

theorem centeredAmbientCompile_smooth (m:ℕ) :
    ContDiff ℝ 1 (centeredAmbientCompile m) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro k
    exact (contDiff_apply ℝ (fun _ : Fin (width m)=>ℝ) k.val).comp
      ((packedData_smooth m).compile m |>.comp contDiff_fst)
  · exact contDiff_snd

theorem centeredAmbientCompile_surj_domain {m:ℕ} (hm:2≤m)
    (x:ChartAmbient m) (hx:x∈chartDomain m) :
    ∃ y:ChartAmbient m, y.2=x.2 ∧ centeredAmbientCompile m y=x := by
  let z : NormalizedSource m := (normalizedFreeEquiv m).symm ⟨x.1,hx.1⟩
  refine ⟨(packCentered m (centerExtract z),x.2),rfl,?_⟩
  apply Prod.ext
  · funext k
    change (packedData m (packCentered m (centerExtract z))).compile m k.val=x.1 k
    rw [packed_compile_extract z hm]
    have he := (normalizedFreeEquiv m).apply_symm_apply ⟨x.1,hx.1⟩
    exact congrFun (congrArg Subtype.val he) k
  · rfl

end
end MF01.General
