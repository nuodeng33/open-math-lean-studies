import CurveLocal

namespace CurveTensor
variable {I V : Type*} [AddCommGroup V]

def Ends (es : List (Edge I V)) (i : I) :=
  ∃ e ∈ es, i = e.i ∨ i = e.j

omit [AddCommGroup V] in
theorem marked (S : I → Prop) (es : List (Edge I V)) (i : I) :
    indices S es i ↔ S i ∨ Ends es i := by
  induction es generalizing S with
  | nil => simp [indices, Ends]
  | cons e es ih =>
    rw [indices, ih]
    simp [enlarge, Ends]
    simp only [or_assoc, or_left_comm, or_comm]

omit [AddCommGroup V] in
theorem clean {S : I → Prop} {es : List (Edge I V)}
    (hm : Matches S es) {i : I} (hi : S i) : ¬ Ends es i := by
  induction es generalizing S with
  | nil => simp [Ends]
  | cons e es ih =>
    obtain ⟨⟨_,ha,hb⟩,hh⟩ := hm
    rintro ⟨f,hf,hfi⟩
    rcases List.mem_cons.mp hf with rfl|hf
    · rcases hfi with rfl|rfl
      · exact ha hi
      · exact hb hi
    · exact ih hh (.inr (.inr hi)) ⟨f,hf,hfi⟩

omit [AddCommGroup V] in
theorem packing [DecidableEq I] {S : I → Prop} {es : List (Edge I V)}
    (hm : Matches S es) (U : Finset I)
    (hits : ∀ e ∈ es, e.i ∈ U ∨ e.j ∈ U) :
    es.length ≤ U.card := by
  induction es generalizing U S with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,hh⟩ := hm
    have ha : ∃ i ∈ U, enlarge S e i := by
      rcases hits e (by simp) with hl|hr
      · exact ⟨e.i,hl,.inl rfl⟩
      · exact ⟨e.j,hr,.inr (.inl rfl)⟩
    obtain ⟨i,hi,hc⟩ := ha
    have ht : ∀ f ∈ es, f.i ∈ U.erase i ∨ f.j ∈ U.erase i := by
      intro f hf
      have hi' := clean hh hc
      rcases hits f (List.mem_cons_of_mem _ hf) with hl|hr
      · exact .inl (Finset.mem_erase.mpr
          ⟨fun h => hi' ⟨f,hf,.inl h.symm⟩,hl⟩)
      · exact .inr (Finset.mem_erase.mpr
          ⟨fun h => hi' ⟨f,hf,.inr h.symm⟩,hr⟩)
    have hu := ih hh _ ht
    rw [Finset.card_erase_of_mem hi] at hu
    have hv := Finset.card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
    rw [List.length_cons]
    omega

theorem price_zero {S : I → Prop} {es : List (Edge I V)} (hm : Matches S es)
    {j : ℕ} (hj : j < es.length) {Q : V →+ V →+ ℤ} {t : I → V}
    (ht : CanDelete Q j t) :
    price (cost Q id t) es = 0 := by
  classical
  obtain ⟨U,hU,h⟩ := ht
  by_contra hs
  have hits : ∀ e ∈ es, e.i ∈ U ∨ e.j ∈ U := by
    intro e he
    by_cases ha : e.i ∈ U
    · exact Or.inl ha
    by_cases hb : e.j ∈ U
    · exact Or.inr hb
    apply False.elim
    apply hs
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    exact ⟨e,he,by simp [cost,h e.i ha e.j hb]⟩
  exact (not_lt_of_ge ((packing hm U hits).trans hU)) hj

end CurveTensor
