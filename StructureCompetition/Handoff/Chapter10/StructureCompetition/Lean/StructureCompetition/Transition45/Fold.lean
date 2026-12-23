module

public import StructureCompetition.Transition45.Coordinate

/-! A signed analytic quadratic normal form obtained from the two derivative tests. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}
variable {c : P → ℝ} {d : ℝ} {u s : P × ℝ → ℝ}

def level (f : P × ℝ → ℝ) (c : P → ℝ) (q : P) := f (q,c q)

def wall (f : P × ℝ → ℝ) (c : P → ℝ) (d : ℝ) (w : P × ℝ) :=
  d * (w.2 - level f c w.1)

structure Fold (f : P × ℝ → ℝ) (p : P) (t : ℝ) (c : P → ℝ) (d : ℝ)
    (u s : P × ℝ → ℝ) : Prop where
  contact : Contact f p t
  center : AnalyticAt ℝ c p
  critical : Branch (vertical f) 0 p t c
  sign : d=1 ∨ d= -1
  coordinates : Chart u p t 0 s
  identity : ∀ᶠ z in 𝓝 (p,t), d*(f z-level f c z.1) = u z ^ 2

theorem Contact.fold [CompleteSpace P] (h : Contact f p t) :
    ∃ c d u s, Fold f p t c d u s := by
  obtain ⟨c,g,hg⟩ := h.prepare
  obtain ⟨d,sign,ha,hr,he,id⟩ := hg.orient
  obtain ⟨s,hs⟩ := chart ha hr he
  exact ⟨c,d,_,s,h,hg.center,hg.critical,sign,hs,id⟩

theorem Fold.nonzero (h : Fold f p t c d u s) : d ≠ 0 := by
  rcases h.sign with rfl|rfl <;> norm_num

theorem Fold.level (h : Fold f p t c d u s) : AnalyticAt ℝ (level f c) p :=
  h.contact.analytic.comp_of_eq (analyticAt_id.prod h.center) (Prod.ext rfl h.critical.start)

theorem Fold.analytic (h : Fold f p t c d u s) (r : ℝ) :
    AnalyticAt ℝ (wall f c d) (p,r) :=
  analyticAt_const.mul (analyticAt_snd.sub (h.level.comp (f := Prod.fst) (x := (p,r)) analyticAt_fst))

theorem Fold.through (h : Fold f p t c d u s) : wall f c d (p,f (p,t)) = 0 := by
  simp [wall,Transition45.level,h.critical.start]

theorem Fold.solve (h : Fold f p t c d u s) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), d*(f (z.1,s z)-Transition45.level f c z.1) = z.2^2 := by
  filter_upwards [h.coordinates.section.eventually h.identity,h.coordinates.right] with z hz eq
  exact hz.trans (congrArg (fun a : ℝ => a^2) eq)

end
end StructureCompetition.Transition45
