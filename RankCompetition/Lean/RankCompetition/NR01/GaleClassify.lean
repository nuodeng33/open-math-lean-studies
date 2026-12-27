module

public import RankCompetition.NR01.GaleClassTransport
public import RankCompetition.NR01.GaleClassCount
public import RankCompetition.NR01.GaleClassVerified

/-!
# The 32 roster alternatives for every four-dimensional report
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

open Classify

theorem classify (h : Evidence) : ∃ i < 32, Occurs (catalogue i) := by
  obtain ⟨s,t,ht,h⟩ := h
  obtain ⟨m,hm,hc⟩ := encode_colors s
  obtain ⟨d,hd,he⟩ := encode_ties t ht
  obtain ⟨_,hf,_⟩ := h (fun _ => 0)
  have hl := enough_spokes hm hd hc he hf
  obtain ⟨i,hi,_,hcover⟩ := covering hm hd hc he (verified hm hd) hl
  exact ⟨i,hi,hcover.occurs h⟩


end RankCompetition.NR01.Gale
