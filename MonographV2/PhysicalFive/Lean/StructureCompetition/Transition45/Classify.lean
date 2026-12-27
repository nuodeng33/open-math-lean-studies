module

public import StructureCompetition.Transition45.Sheets

/-! The square coordinate gives all local roots, each real analytic on the open positive side. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}
variable {c : P → ℝ} {d : ℝ} {u s : P × ℝ → ℝ}

theorem Fold.sheets (h : Fold f p t c d u s) (he : f (p,t)=0) :
    Sheets f p t (score f c d) (root (score f c d) s) := by
  let w := score f c d
  have neighborhood : ∀ᶠ q in 𝓝 p, ∀ i, u (q,s (input w i q)) = radical i (w q) ∧
      d*(f (q,s (input w i q))-Transition45.level f c q) = radical i (w q)^2 ∧
      AnalyticAt ℝ s (input w i q) := by
    refine eventually_all.mpr fun i => ?_
    exact (h.input_limit he i).eventually (h.coordinates.right.and
      (h.solve.and h.coordinates.inverse.eventually_analyticAt))
  refine ⟨h.at_zero he,h.score_analytic,fun i => (h.roots he i).1,fun i => (h.roots he i).2,
    ?_,?_,?_,?_⟩
  · filter_upwards [neighborhood] with q hq
    intro hp i
    have hz := (hq i).2.1.trans (radical_sq i hp)
    have ht : f (q,s (input w i q))-Transition45.level f c q = 0-Transition45.level f c q :=
      mul_left_cancel₀ h.nonzero hz
    exact sub_left_inj.mp ht
  · filter_upwards [h.identity,h.coordinates.left] with z ex back
    intro hz
    have eq : u z^2 = w z.1 := ex.symm.trans (by rw [hz];rfl)
    obtain ⟨pos,i,eq'⟩ := radical_eq.mp eq
    refine ⟨pos,i,?_⟩
    change s (z.1,radical i (w z.1)) = z.2
    rw [eq',back]
  · filter_upwards [neighborhood,h.score_analytic.eventually_analyticAt] with q hq ha
    intro hp
    refine ⟨?_,fun i => (hq i).2.2.comp (input_analytic ha hp i)⟩
    intro i j hij
    apply radical_injective hp
    exact (hq i).1.symm.trans
      ((congrArg (fun a => u (q,a)) hij).trans (hq j).1)
  exact Eventually.of_forall fun q hq => by simp [root,input,hq,radical_zero]

end
end StructureCompetition.Transition45
