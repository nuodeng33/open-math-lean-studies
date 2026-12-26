module

public import RankCompetition.TR05.RowHigh

/-!
Enlarging a tensor format. Duplicate a chosen parameter in all enlarged
coordinate blocks and retest on different sections. Each free coordinate
then occurs in at least one copy of a certified mixed system.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical
namespace RankCompetition.TR05.Radix

variable {d a h : ℕ} {n : Fin d → ℕ} {m : Fin a → ℕ}
  {π : Fin h → Fin a}

theorem place (p : Full n) (hb : balanced m π = true) (f : Fin a ↪ Fin d)
    (hn : ∀ i, m i ≤ n (f i)) :
    ∃ e : Fin h → Coord p univ, Function.Injective e ∧
      ∀ j, (e j).1.val = f (π j) := by
  have he (i : Fin a) :
      Nonempty ({j // π j = i} ↪ {j : Fin (n (f i)) // j ≠ p (f i)}) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
    have hl := List.all_eq_true.mp hb i (List.mem_finRange _)
    rw [beq_iff_eq] at hl
    rw [Fintype.card_subtype,← List.toFinset_finRange h,
      List.filter_toFinset,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),hl]
    exact Nat.sub_le_sub_right (hn i) _
  let g (i : Fin a) := (he i).some
  let h' : (Σ i, {j // π j = i}) → Coord p univ := fun ij =>
    ⟨⟨f ij.1,mem_univ _⟩,g _ ij.2⟩
  have hi : Function.Injective h' := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    have he : f i = f j := congrArg (fun x : Coord p univ => x.1.val) h
    obtain rfl := f.injective he
    have ht : g i s = g i t := eq_of_heq (Sigma.mk.inj h).2
    rw [(g i).injective ht]
  exact ⟨_,hi.comp (Equiv.sigmaFiberEquiv π).symm.injective,fun _ => rfl⟩

theorem sections {K F : Type} (π : Fin h → Fin a) (hh : 0 < h)
    (ρ : K → F) (g : Fin h → K) (hi : Function.Injective g)
    (hm : ∀ i j, ρ (g i) = ρ (g j) → π i = π j) :
    ∃ τ : K → Fin h, ∀ c : K, ∃ e : Fin h ↪ K,
      (∀ j, τ (e j) = j) ∧ e (τ c) = c ∧
      ∀ i j, ρ (e i) = ρ (e j) → π i = π j := by
  let any (c : K) := if h' : ∃ j, ρ c = ρ (g j) then h'.choose else ⟨0,hh⟩
  let τ := Function.extend g id any
  have ht (j : Fin h) : τ (g j) = j := hi.extend_apply id any j
  have hc (c : K) (j : Fin h) (he : ρ c = ρ (g j)) : π (τ c) = π j := by
    by_cases h' : ∃ i, g i = c
    · obtain ⟨i,rfl⟩ := h'
      rw [ht]
      exact hm _ _ he
    have hj : ∃ i, ρ c = ρ (g i) := ⟨j,he⟩
    unfold τ
    rw [Function.extend_apply' _ _ _ h']
    unfold any
    rw [dite_eq_left hj]
    exact hm _ _ (hj.choose_spec.symm.trans he)
  refine ⟨τ,?_⟩
  intro c
  let e (i : Fin h) := if i = τ c then c else g i
  have he : Function.LeftInverse τ e := by
    intro i
    simp only [e]; split
    · exact (by assumption : i = τ c).symm
    exact ht i
  refine ⟨⟨e,he.injective⟩,he,by simp [e],?_⟩
  intro i j
  change ρ (e i) = ρ (e j) → _
  by_cases a : i = τ c <;> by_cases b : j = τ c
  · simp [a,b]
  · simpa [e,a,b] using hc c j
  · simp only [e,ite_eq_right a,b,ite_true]
    exact fun h' => (hc c i h'.symm).symm
  · simpa [e,a,b] using hm i j

theorem placement (p : Full n) {rows : List (List (Fin h))}
    (hb : balanced m π = true) (f : Fin a ↪ Fin d)
    (hn : ∀ i, m i ≤ n (f i)) (hh : 0 < h)
    (hr : ∀ s ∈ rows, 2 ≤ s.length ∧ (s.map π).Nodup) :
    ∃ τ : Coord p univ → Fin h, ∀ c, ∃ e : Fin h ↪ Coord p univ,
      (∀ j, τ (e j) = j) ∧ e (τ c) = c ∧ Meets (chart p univ) e rows := by
  obtain ⟨g,hi,hg⟩ := place p hb f hn
  obtain ⟨τ,ht⟩ := sections π hh (fun t : Coord p univ => t.1.val) g hi
    (fun i j h => f.injective ((hg i).symm.trans (h.trans (hg j))))
  refine ⟨τ,?_⟩
  intro c
  obtain ⟨e,he,hc,hm⟩ := ht c
  refine ⟨e,he,hc,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hr _ hs
  refine ⟨by rwa [List.toFinset_card_of_nodup (List.Nodup.of_map _ hd)],?_⟩
  apply cell
  intro u hu v hv H
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
  exact congrArg e (List.inj_on_of_nodup_map hd (List.mem_toFinset.mp hi)
    (List.mem_toFinset.mp hj) (hm i j (congrArg Subtype.val H)))

end RankCompetition.TR05.Radix
