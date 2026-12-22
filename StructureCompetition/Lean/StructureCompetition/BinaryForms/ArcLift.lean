module

public import StructureCompetition.BinaryForms.ArcCount

/-! Transport the other contacts into the open interval of length π ending at the chosen critical endpoint. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {s : ℝ}

theorem chain_at (hp : Form d P) (hf : Feasible d P) (hn : Nonconstant d P)
    (hs : s∈critical d P) (hc : (contacts d P \ {s}).ncard+1=d) :
    ∃ S, ArcChain d P (s-π) S ∧ S.card+1=d := by
  let b := s-π
  have he : b+π=s := sub_add_cancel _ _
  have hs' : s∈Ioc b (b+π) := by rw [he];exact ⟨by unfold b;linarith [pi_pos],le_rfl⟩
  have hf' : (contacts d P \ {s}).Finite := (contact_count hp hf hn).1.sdiff
  let S := hf'.toFinset
  have hm (t) : t∈S ↔ t∈contacts d P ∧ t≠s := hf'.mem_toFinset
  let T := insert s S
  have hl (t) (ht : t∈T) : t∈Ioc (-(π/2)) (-(π/2)+π) := by
    rw [←period_chart]
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hs.1
    exact ((hm _).mp ht).1.1
  have hi := chart_inj hl b
  have hv : (S.image (chart b)).card+1=d := by
    rw [Finset.card_image_of_injOn (hi.mono (by
      intro t ht
      exact Finset.mem_insert_of_mem ht))]
    rwa [Set.ncard_eq_toFinset_card _ hf'] at hc
  refine ⟨S.image (chart b),chain_of_contacts hp hf hn (b := b) (by rw [he];exact hs.2)
    ?_ ?_ hv,hv⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    have g := chart_mem b x
    refine ⟨g.1,lt_of_le_of_ne g.2 (fun h => ((hm _).mp hx).2 ?_)⟩
    exact hi (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _)
      (h.trans (he.trans (chart_self hs').symm))
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  rw [Active,trace_chart]
  exact ((hm _).mp hx).1.2

theorem single_inactive (hp : Form d P) (hf : Feasible d P) (hn : Nonconstant d P)
    (hd : (critical d P).ncard=d) (hc : (contacts d P).ncard+1=d) :
    ∃ s∈critical d P, |traceForm d P s|<1 ∧
      ∃ S, ArcChain d P (s-π) S ∧ S.card+1=d := by
  have ht : contacts d P ⊂ critical d P := by
    refine ⟨contacts_critical hp hf,fun hs => ?_⟩
    have he := Set.Subset.antisymm hs (contacts_critical hp hf)
    rw [he] at hd
    omega
  obtain ⟨s,hs,hs'⟩ := (Set.ssubset_iff_exists.mp ht).2
  have hv : |traceForm d P s|<1 := lt_of_le_of_ne ((trace_le _ _ _).trans hf)
    (fun h => hs' ⟨hs.1,h⟩)
  have he : contacts d P \ {s}=contacts d P := by
    ext x
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,fun he => hs' ((show x=s from he) ▸ hx)⟩⟩
  exact ⟨s,hs,hv,chain_at hp hf hn hs (by rwa [he])⟩

end
end StructureCompetition.BinaryForms
