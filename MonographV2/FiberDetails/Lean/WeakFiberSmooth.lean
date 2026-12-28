import WeakFiberEmbed

namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

@[fun_prop] theorem slot_analytic (j : ℕ) : ContDiff ℝ ω (slot j) := by
  unfold slot
  by_cases hj : j < 43
  · simp only [dite_eq_left hj]
    fun_prop
  · simp only [dite_eq_right hj]
    fun_prop

theorem small_smooth (j : ℕ) : Smooth (small j) := by
  unfold small cut
  prove_rows

theorem seedLow_smooth (j : ℕ) : Smooth (seedLow j) := by
  unfold seedLow
  prove_rows

theorem seedH_smooth : Smooth (fun x => (seedPrefix x).H) := by
  simp only [seedPrefix,Prefix.H]
  prove_rows

theorem seedL_smooth : Smooth (fun x => (seedPrefix x).L) := by
  simp only [seedPrefix,Prefix.L,quartic]
  prove_rows

theorem middle_smooth : Smooth middle := by
  unfold middle
  refine (((((((small_smooth 7).add (small_smooth 11)).add (Smooth.C ?_)).mul seedL_smooth).sub
    ((Smooth.C ?_).mul seedH_smooth)).add ((Smooth.C ?_).mul (small_smooth 11))).add
    ((Smooth.C ?_).mul (small_smooth 7))).add ((Smooth.C ?_).mul (seedLow_smooth 16)) |>.add (Smooth.C ?_)
  all_goals fun_prop

theorem bottom_smooth : Smooth bottom := by
  unfold bottom
  refine (((((small_smooth 7).mul (small_smooth 11)).sub ((Smooth.C ?_).mul seedH_smooth)).add
    ((Smooth.C ?_).mul (seedLow_smooth 23))).add (small_smooth 32)).add (Smooth.C ?_)
  all_goals fun_prop

theorem smooth_lift : ContDiff ℝ ω liftSeed := by
  unfold liftSeed
  refine ContDiff.prodMk ?_ (ContDiff.prodMk (ContDiff.prodMk ?_
    (ContDiff.prodMk ?_ (middle_smooth.collect.prodMk bottom_smooth.collect)))
      (ContDiff.prodMk (ContDiff.prodMk ?_
        ((seedLow_smooth 16).collect.prodMk (seedLow_smooth 23).collect)) ?_))
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const (c:=(-1/2:ℝ))
    · exact slot_analytic 0
    · exact slot_analytic 1
    · exact slot_analytic 2
    · exact slot_analytic 3
    · exact slot_analytic 4
    · exact slot_analytic 5
    · exact slot_analytic 6
  · fun_prop
  · fun_prop
  · fun_prop
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact slot_analytic 37
    · exact slot_analytic 38
    · exact slot_analytic 39
    · exact slot_analytic 40
    · exact slot_analytic 41
    · exact slot_analytic 42

end
end StructureCompetition.PencilSelection.WeakFiber
