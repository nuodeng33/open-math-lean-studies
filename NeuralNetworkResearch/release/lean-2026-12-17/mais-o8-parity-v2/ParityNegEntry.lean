import ParityEntry

/-! One and the same measurable physical domain on the negative
    side, for the excision estimate and the first-step image. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Filter Real Set
open scoped Topology

variable {η δ R ε d : ℝ} {S : State}

def NegEntry (η δ R ε : ℝ) :=
  {S : State | Trace η S ∧ a S < 0 ∧ a (Z η 1 S) < R ∧ closeTo η δ S ∧
     distSq (terminal η (endpoint η S)) S < ε}

theorem NegEntry_m (η δ R ε : ℝ) : MeasurableSet (NegEntry η δ R ε) := by
  simp only [NegEntry,closeTo,Set.setOf_and]
  exact (trace_m η).inter ((measurableSet_lt am measurable_const).inter
    ((measurableSet_lt (am.comp (zm η 1)) measurable_const).inter
     ((measurableSet_lt (state_energy_m.sub ((tRay_m η).comp (endpoint_m η))) measurable_const).inter
       (measurableSet_lt (distSq_m ((terminal_m η).comp (endpoint_m η)) measurable_id)
         measurable_const))))

attribute [local irreducible] pattern live

theorem negEntry_spec (he : 0 < η) (h : Guarded η d δ) (hx : S ∈ NegEntry η δ R ε) :
    a S < 0 ∧ 0 < endpoint η S ∧
    VisibleEnd η S (terminal η (endpoint η S)) ∧
    localized d 1 η (fun n => Z η n S) (terminal η (endpoint η S)) ∧
    live L (u S) = pattern Length827Bridge.full ∧
    distSq (terminal η (endpoint η S)) S < ε ∧
    Z η 1 S ∈ Entry η δ R ∧ endpoint η (Z η 1 S) = endpoint η S := by
  obtain ⟨ht,ha,hr,hc,hd⟩ := hx
  obtain ⟨hv,hl,hf,_⟩ := h S ht hc
  exact ⟨ha,ht.1,hv,hl,hf 0 ha,hd,into_entry he h ht ha hr hc⟩

theorem negEntry_sub (h : Guarded η d δ) : NegEntry η δ R ε ⊆ minus η := by
  rintro S ⟨ht,ha,_,hc,_⟩
  exact (local_sign (h S ht hc).1 (trace_flip ht)).2.mpr ha

theorem entry_sub (h : Guarded η d δ) : Entry η δ R ⊆ plus η := by
  rintro S ⟨ht,ha,_,hc⟩
  exact (local_sign (h S ht hc).1 (trace_flip ht)).1.mpr ha

end MAIS.CoinLine.Parity.Original
