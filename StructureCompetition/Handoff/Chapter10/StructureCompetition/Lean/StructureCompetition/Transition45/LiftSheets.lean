module

public import StructureCompetition.Transition45.Tangential

/-! Restore the eliminated coordinates and exhaust the complete local fiber. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {p : P} {a : X} {t : ℝ} {F : P × (X × ℝ) → Y × ℝ}
    {v : P × ℝ → X} {s : Bool → P → ℝ} {w : P → ℝ}

def liftRoot (v : P × ℝ → X) (s : Bool → P → ℝ) (i : Bool) (q : P) :=
  (v (q,s i q),s i q)

omit [CompleteSpace P] [CompleteSpace Y] [NormedSpace ℝ Y] in
theorem Sheets.lift (h : Sheets (scalar F v) p t w s)
    (hv : AnalyticAt ℝ v (p,t)) (hb : Branch (tangent F) 0 (p,t) a v) :
    Sheets F p (a,t) w (liftRoot v s) := by
  refine ⟨h.wall_zero,h.analytic,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [liftRoot,h.through,hb.start]
  · intro i
    exact (hv.continuousAt.comp_of_eq (continuousAt_id.prodMk (h.cont i))
      (Prod.ext rfl (h.through i))).prodMk (h.cont i)
  · have near : ∀ᶠ q in 𝓝 p, ∀ i, tangent F ((q,s i q),v (q,s i q)) = 0 :=
      eventually_all.mpr fun i => (h.tendsto i).eventually hb.solves
    filter_upwards [near,h.exists_near] with q solved hs
    exact fun pos i => Prod.ext (solved i) (hs pos i)
  · have ht : Tendsto (fun z : P × (X × ℝ) => (z.1,z.2.2)) (𝓝 (p,a,t)) (𝓝 (p,t)) :=
      continuousAt_fst.prodMk continuousAt_snd.snd
    filter_upwards [tangent_iff hb,ht.eventually h.covers] with z he cover
    intro root
    obtain ⟨eq,hl⟩ := he.mp root
    obtain ⟨pos,i,hi⟩ := cover hl
    refine ⟨pos,i,?_⟩
    change s i z.1 = z.2.2 at hi
    rw [liftRoot,hi,eq]
  · have near : ∀ᶠ q in 𝓝 p, ∀ i, AnalyticAt ℝ v (q,s i q) :=
      eventually_all.mpr fun i => (h.tendsto i).eventually hv.eventually_analyticAt
    filter_upwards [near,h.split] with q an split
    intro pos
    obtain ⟨inj,analytic⟩ := split pos
    refine ⟨fun _ _ eq => inj (congrArg Prod.snd eq),fun i => ?_⟩
    exact ((an i).comp_of_eq (analyticAt_id.prod (analytic i)) rfl).prod (analytic i)
  filter_upwards [h.join] with q eq
  intro hz
  rw [liftRoot,eq hz,liftRoot]

end
end StructureCompetition.Transition45
