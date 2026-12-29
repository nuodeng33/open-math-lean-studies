import HalfNormal

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Nonempty B] {S : B → Set (V ι)}

omit [Nonempty B] in
theorem lowerMenu {T : Finset B} (ht : T.Nonempty) (s : Finset ι) (r : ℝ)
    (h : ∀ a ∈ T, r ≤ strategyErr S a (bits s)) :
    r ≤ menuErr S (cube ι) T ht := by
  have hp : r ≤ menuPointErr S T ht (bits s) := Finset.le_inf' ht _ h
  exact hp.trans (menuPointErr_le_menuErr S compact T ht (Set.mem_range_self s))

theorem one (he : ∀ b, (S b).Nonempty) (h : ∀ b, ∃ x, Normal (S b) x) :
    1/2 ≤ W S (cube ι) 1 := by
  apply le_csInf (W_set_nonempty S (cube ι) (by decide : 1 ≤ 1))
  rintro _ ⟨T,ht,hc,rfl⟩
  obtain ⟨b,hb⟩ := ht
  obtain ⟨x,hx⟩ := h b
  obtain ⟨s,hs⟩ := splitSix x hx.1
  apply lowerMenu _ s
  intro a ha
  rw [card_le_one.mp hc a ha b hb]
  exact point hx (he b) s (by linarith)

theorem two (he : ∀ b, (S b).Nonempty) (h : ∀ b, ∃ x, Normal (S b) x) :
    1/6 ≤ W S (cube ι) 2 := by
  classical
  apply le_csInf (W_set_nonempty S (cube ι) (by decide : 1 ≤ 2))
  rintro _ ⟨T,ht,hc,rfl⟩
  obtain ⟨b,c,_,hc⟩ : ∃ b c, b ∈ T ∧ ∀ a ∈ T, a=b ∨ a=c := by
    rcases hc.eq_or_lt with eq | lt
    · obtain ⟨b,c,_,rfl⟩ := card_eq_two.mp eq
      exact ⟨b,c,by simp,by simp⟩
    obtain ⟨b,hb⟩ := ht
    exact ⟨b,b,hb,fun a ha => Or.inl (card_le_one.mp (by omega : T.card ≤ 1) a ha b hb)⟩
  obtain ⟨x,hx⟩ := h b
  obtain ⟨y,hy⟩ := h c
  obtain ⟨s,hs,hs'⟩ := shared x y hx.1 hy.1
  apply lowerMenu _ s
  intro a ha
  rcases hc a ha with rfl | rfl
  · exact point hx (he a) s (by linarith)
  · exact point hy (he a) s (by linarith)

end HalfTest
