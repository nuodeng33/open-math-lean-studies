import Mathlib.Data.Finset.Card

/-! Finite cancellation for a prescribed surviving set. The relation
in this lemma will be witnessed by the actual B pair surgery. -/
namespace MultiplicationBudget.DropUnion

theorem keep_prescribed_subset {α : Type*} (D : Finset α → Prop)
    (step : ∀ (F H : Finset α) (x y : α), x ≠ y → x ∉ H → y ∉ H →
      (∀ z, z ∈ F ↔ z ∈ H ∨ z=x ∨ z=y) → D F → D H)
    {A F : Finset α} (ha : A ⊆ F) (hc : F.card % 2 = A.card % 2) (hd : D F) :
    D A := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases he : A = F
    · exact he.symm ▸ hd
    have hs : A ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨ha,he⟩
    have hlt := Finset.card_lt_card hs
    have htwo : 1 < (F \ A).card := by rw [Finset.card_sdiff_of_subset ha];omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨hxf,hxa⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyf,hya⟩ := Finset.mem_sdiff.mp hy
    let H := (F.erase x).erase y
    have hxy' := Finset.mem_erase.mpr ⟨hxy.symm,hyf⟩
    have hcard : H.card = F.card-2 := by
      rw [Finset.card_erase_of_mem hxy',Finset.card_erase_of_mem hxf];omega
    have hsub : H ⊂ F := Finset.ssubset_iff_subset_ne.mpr
      ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),by
        intro e
        rw [e] at hcard
        omega⟩
    have hkeep : A ⊆ H := by
      intro z hz
      have hzx : z ≠ x := fun e => hxa (e ▸ hz)
      have hzy : z ≠ y := fun e => hya (e ▸ hz)
      exact Finset.mem_erase.mpr ⟨hzy,Finset.mem_erase.mpr ⟨hzx,ha hz⟩⟩
    have hsame : H.card % 2 = A.card % 2 := by omega
    apply ih H hsub hkeep hsame
    refine step F H x y hxy (by simp [H]) (by simp [H]) ?_ hd
    intro z
    simp only [H,Finset.mem_erase]
    constructor
    · intro hz
      by_cases hzx : z=x
      · exact Or.inr (Or.inl hzx)
      by_cases hzy : z=y
      · exact Or.inr (Or.inr hzy)
      exact Or.inl ⟨hzy,hzx,hz⟩
    rintro (⟨_,_,hz⟩|rfl|rfl)
    · exact hz
    · exact hxf
    exact hyf

#print axioms keep_prescribed_subset
end MultiplicationBudget.DropUnion
