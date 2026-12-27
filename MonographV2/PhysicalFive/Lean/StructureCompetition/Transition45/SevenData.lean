module

public import StructureCompetition.Transition45.Indicator

/-! Assemble three regular continuations, one strict discriminant test and three folds in a single source. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {p : P} {F : P × X → Y} {G : Set (P × X)} {D : P × X → ℝ}
    {y : Site → X} {W : P → Shape} {b : ∀ i, Tag i → P → X}

def ordinary (j : Fin 3) : Site := .inl (.inl j)
def contactSite : Site := .inl (.inr ())
def mixed (j : Fin 3) : Site := .inr j

structure SevenData (F : P × X → Y) (G : Set (P × X)) (D : P × X → ℝ)
    (p : P) (y : Site → X) (W : P → Shape) (b : ∀ i, Tag i → P → X) : Prop where
  separate : Function.Injective y
  regular : ∀ j : Fin 3 ⊕ Unit,
    AnalyticAt ℝ (b (.inl j) ()) p ∧ Branch F 0 p (y (.inl j)) (b (.inl j) ())
  strict : ∀ j, G ∈ 𝓝 (p,y (ordinary j))
  test : ∀ᶠ z in 𝓝 (p,y contactSite), z ∈ G ↔ 0 < D z
  disc : (fun q => W q 0) = fun q => D (q,b contactSite () q)
  disc_zero : D (p,y contactSite) = 0
  disc_analytic : AnalyticAt ℝ D (p,y contactSite)
  open_fold : ∀ j, G ∈ 𝓝 (p,y (mixed j))
  folds : ∀ j, Sheets F p (y (mixed j)) (fun q => W q j.succ) (b (mixed j))

theorem SevenData.packet [CompleteSpace X] (h : SevenData F G D p y W b) (i : Site) :
    Packet F G p (y i) (b i) (active W i) (clear W i) := by
  rcases i with (i|i)|i
  · obtain ⟨ha,hb⟩ := h.regular (.inl i)
    exact hb.regular_packet ha (h.strict i)
  · cases i
    obtain ⟨ha,hb⟩ := h.regular (.inr ())
    have he : active W contactSite =
        fun q (_ : Unit) => 0 < D (q,b contactSite () q) := by
      funext q _
      change (0 < W q 0) = _
      rw [show W q 0 = D (q,b contactSite () q) from congrFun h.disc q]
    change Packet F G p (y contactSite) (b contactSite) (active W contactSite) _
    rw [he]
    exact hb.disc_packet ha D h.test
  exact (h.folds i).packet (h.open_fold i)

theorem SevenData.zero (h : SevenData F G D p y W b) : W p = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => (h.folds j).wall_zero) i
  change W p 0 = 0
  rw [show W p 0 = D (p,b contactSite () p) from congrFun h.disc p]
  exact (congrArg (fun x => D (p,x)) (h.regular (.inr ())).2.start).trans h.disc_zero

end
end StructureCompetition.Transition45
