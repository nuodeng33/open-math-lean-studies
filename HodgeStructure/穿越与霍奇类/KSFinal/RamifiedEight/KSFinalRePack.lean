import KSFinalReBasic

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

theorem slots_of_cover (hE : 0 < E) (hH : 0 < H)
    (h : Covers (ok K E H c) j) : Slots E H j c := by
  obtain ⟨s,hs,hcard,hall⟩ := h
  let _ : Nonempty ↥s := ⟨⟨_,hs.choose_spec⟩⟩
  have hs' : Fintype.card ↥s ≤ Fintype.card (Fin j) := by simpa using hcard
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hs'
  let pick := Function.invFun g
  let j0 : Fin E := ⟨0,hE⟩
  obtain ⟨e0,_,h0⟩ := hall j0
  have he := (accepted K hH j0).mp h0
  let allowed := fun e => 0 < e ∧ e*H ≤ c
  let f := fun i => if allowed (pick i).val then (pick i).val else e0
  have hf : ∀ i, 0 < f i ∧ f i*H ≤ c := by
    intro i
    unfold f
    split
    · assumption
    · exact ⟨he.1,he.2.1⟩
  refine ⟨f,hf,?_⟩
  rintro (_ | a) ha hle
  · omega
  let i : Fin E := ⟨a,hle⟩
  obtain ⟨x,hx,hix⟩ := hall i
  have hx' := (accepted K hH i).1 hix
  let p : ↥s := ⟨x,hx⟩
  have hp : pick (g p) = p := Function.leftInverse_invFun g.injective p
  have hv : allowed p.val := ⟨hx'.1,hx'.2.1⟩
  refine ⟨g p,?_⟩
  rw [show f (g p) = p.val by unfold f; rw [hp,ite_eq_left hv]]
  exact hx'.2.2

theorem cover_iff (K : Type) [Field K] (hE : 0 < E) (hH : 0 < H) (hj : 0 < j) :
    Covers (ok K E H c) j ↔ Slots E H j c :=
  ⟨slots_of_cover hE hH,slots_cover K hH hj⟩

theorem slots_mono {k : ℕ} (hj : j ≤ k) (h : Slots E H j c)
    (hE : 0 < E) (hH : 0 < H) (hj' : 0 < j) : Slots E H k c := by
  obtain ⟨T,ht,hc,ha⟩ := slots_cover ℚ hH hj' h
  exact slots_of_cover (K:=ℚ) hE hH ⟨T,ht,hc.trans hj,ha⟩

end RamifiedEight
end
end KSFinal
