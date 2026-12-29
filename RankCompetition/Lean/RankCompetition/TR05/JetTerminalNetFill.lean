module

public import RankCompetition.TR05.JetTerminalNetView
public import RankCompetition.TR05.JetCircuitAppend

/-!
Unused sources contribute only radial columns. Filling them preserves the entire trial space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit
variable {I A B : Type}

private theorem retain (D : Net I) (i : I) {z t : I → Seed A B}
    (hk : ∀ s ∈ D.keep i, z s = t s) (he : ∀ s, z s = t s ∨ z s = 0) :
    D.test i z ≤ D.test i t := by
  have hi := hk i (mem_insert_self ..)
  have hf := hk (D.f i) (mem_insert_of_mem (mem_insert_self ..))
  have hp (s : I) (hs : s ∈ D.F i) :=
    hk s (mem_insert_of_mem (mem_insert_of_mem hs))
  have ht := D.base i t
  have hv : D.View i z (D.test i t) := by
    constructor
    · rw [hf]; exact ht.ownX
    · rw [hf]; exact ht.ownY
    · intro s hs
      rw [hp s hs]
      exact ht.spread s hs
    · intro s p h
      rcases he s with e | e
      · rw [e]; exact ht.radial s p h
      have h₀ : line (0 : Seed A B) p = 0 := by ext; simp [line,term]
      rw [e,h₀]
      exact (D.test i t).zero_mem
    · intro s
      rw [hp s.val s.property]
      exact ht.ticket s
    · rw [hi]; exact ht.initial
    · rw [hi]; exact ht.whole
    · rw [hi]; exact ht.cut
  exact fun _ hx => hx _ hv

theorem fill [Fintype A] [Fintype B] (D : Net I) (i : I) (z : I → Seed A B)
    (S : Finset I) (hs : ∀ j ∈ S, j ∉ D.keep i) (hz : ∀ j ∈ S, z j = 0) {d : ℕ}
    (hd : d ≤ finrank ℝ (back (D.test i z)))
    (hw : d + ∑ j ∈ S, D.n j ≤ Fintype.card A * Fintype.card B) :
    ∃ t : I → Seed A B, d + ∑ j ∈ S, D.n j ≤ finrank ℝ (back (D.test i t)) ∧
      (∀ j ∉ S, t j = z j) ∧ D.test i z ≤ D.test i t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z,by simpa,fun _ _ => rfl,le_rfl⟩
  | @insert j S hj ih =>
    rw [sum_insert hj] at hw ⊢
    obtain ⟨y,hy,he,hm⟩ := ih (fun s h => hs s (mem_insert_of_mem h))
      (fun s h => hz s (mem_insert_of_mem h)) (by omega)
    obtain ⟨U,hu,hk⟩ := smaller _ hy
    obtain ⟨v,V,hV,hv⟩ := grow U (D.n j) (by omega)
    let t := Function.update y j v
    have same (s : I) (hne : s ≠ j) : t s = y s := Function.update_of_ne hne _ _
    have hyt : D.test i y ≤ D.test i t := by
      apply retain
      · intro s h
        exact (same s (fun e => hs j (mem_insert_self ..) (e ▸ h))).symm
      intro s
      by_cases e : s = j
      · subst s
        exact Or.inr ((he j hj).trans (hz j (mem_insert_self ..)))
      exact Or.inl (same s e).symm
    refine ⟨t,?_,?_,hm.trans hyt⟩
    · have hb : back (D.test i y) ≤ back (D.test i t) := fun _ h => hyt h
      have hj' : t j = v := Function.update_self ..
      have hl : ∀ k < D.n j, line v k ∈ back (D.test i t) := by
        rw [← hj']
        exact (D.base i t).radial j
      have h := Submodule.finrank_mono (hv _ (hu.trans hb) hl)
      rw [hV,hk] at h
      omega
    intro s h
    rw [mem_insert] at h
    exact (same s (fun e => h (Or.inl e))).trans (he s (fun hs' => h (Or.inr hs')))

end RankCompetition.TR05.Jet.Terminal.Net
