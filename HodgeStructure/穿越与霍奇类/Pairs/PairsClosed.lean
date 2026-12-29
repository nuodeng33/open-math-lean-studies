import PairsSpace

noncomputable section
namespace RootBudget
open Polynomial Finset
variable {L d n m k r : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Polynomial ℂ} {p q u v : ℕ → Polynomial ℂ}

omit [DecidableEq ι] in
theorem upperClosedModel (hn : 1 ≤ n) :
    upperData n s m k (permitted (ι:=ι) n m k s) := by
  classical
  intro p
  by_cases h : ∃ w, handles n s p w
  · obtain ⟨w,hw⟩ := h
    exact package hn hw
  · obtain ⟨b⟩ := nonemptyParameter n m k ι hn
    exact ⟨b,fun w hw => (h ⟨w,hw⟩).elim⟩

omit [DecidableEq ι] in
theorem oneSlot (i : ι) (e : Bool) :
    IsClosed {b : Parameter ι n m k | Fit n s ((plan b).fees i) ((plan b).part i) e} := by
  have hfees : Continuous (fun b : Parameter ι n m k => b.val.1 i) :=
    (continuous_apply i).comp (continuous_subtypeVal.fst)
  have hy : Continuous (fun b : Parameter ι n m k => b.val.2 i) :=
    (continuous_apply i).comp (continuous_subtypeVal.snd)
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro b hb
  let d := b.val.1 i
  let W := feasible n s d e n (Cost ι m k)
  have hw : IsClosed (W : Set (Coef n (Cost ι m k))) := W.isClosed_of_finiteDimensional
  refine ⟨{c | c.val.1 i = d} ∩ {c | c.val.2 i ∈ W}ᶜ,?_,?_,?_⟩
  · rintro c ⟨h₁,h₂⟩ hc
    change c.val.1 i = d at h₁
    apply h₂
    change stage n s d e (enc (c.val.2 i))
    rw [←h₁]
    exact hc.2
  · exact ((isOpen_discrete ({d} : Set ℕ)).preimage hfees).inter (hw.isOpen_compl.preimage hy)
  · exact ⟨rfl,fun h => hb ⟨(b.property.2 i).1,h⟩⟩

omit [DecidableEq ι] in
theorem closedAccept (v : Word ι) :
    IsClosed {b : Parameter ι n m k | permitted n m k s b v} := by
  change IsClosed {b : Parameter ι n m k | ∀ i, Fit n s ((plan b).fees i) ((plan b).part i) (v i)}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun i => oneSlot _ _)


end RootBudget
