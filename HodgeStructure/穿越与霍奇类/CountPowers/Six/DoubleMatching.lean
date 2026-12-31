import Slots

namespace SixRows

variable {V W I J : Type*}

open Atom

inductive Paired : Multiset (Atom V I) → Multiset (Atom W J) → Prop where
  | empty : Paired 0 0
  | both (x : Atom V I) (y : Atom W J) {s t} (tail : Paired s t) :
    Paired (x ::ₘ flip x ::ₘ s) (y ::ₘ flip y ::ₘ t)

variable [DecidableEq V] [DecidableEq I]

theorem hasMate {x : Atom V I} {u : Multiset (Atom V I)} (h : good (x ::ₘ u)) :
    flip x ∈ u := by
  apply Multiset.count_pos.mp
  cases x with
  | standard v =>
    have e := Nat.even_iff.mp (h.1 v)
    rw [Multiset.count_cons_self] at e
    rw [flip]
    omega
  | line i b =>
    have e := h.2 i
    cases b <;> simp [difference,flip] at e ⊢ <;> omega

theorem removePair {x : Atom V I} {u : Multiset (Atom V I)}
    (h : good (x ::ₘ flip x ::ₘ u)) : good u := by
  constructor
  · intro v
    have e := Nat.even_iff.mp (h.1 v)
    apply Nat.even_iff.mpr
    cases x with
    | standard v' =>
      simp only [flip, Multiset.count_cons] at e
      split at e <;> omega
    | line i b =>
      simp [flip] at e
      exact e
  · intro i
    have e := h.2 i
    cases x with
    | standard v => simpa [flip,lineCount] using e
    | line j b =>
      cases b <;> simp [flip,lineCount] at e <;> omega

theorem peelPair (u : Multiset (Atom V I)) (h : good u) (hn : u ≠ 0) :
    ∃ x s, u = x ::ₘ flip x ::ₘ s ∧ good s := by
  induction u using Multiset.induction_on with
  | empty => exact (hn rfl).elim
  | cons x t _ =>
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem (hasMate h)
    exact ⟨x,s,rfl,removePair h⟩

variable [DecidableEq W] [DecidableEq J]

theorem pairFromCounts (u : Multiset (Atom V I)) (v : Multiset (Atom W J))
    (hu : good u) (hv : good v) (hc : u.card = v.card) : Paired u v := by
  by_cases he : u=0
  · subst u
    have hv' : v=0 := Multiset.card_eq_zero.mp (by rw [← hc];rfl)
    subst v
    exact Paired.empty
  have hn : v ≠ 0 := fun h => he (Multiset.card_eq_zero.mp (hc.trans (by rw [h];rfl)))
  obtain ⟨x,s,rfl,hx⟩ := peelPair u hu he
  obtain ⟨y,t,rfl,hy⟩ := peelPair v hv hn
  apply Paired.both
  exact pairFromCounts s t hx hy (by simp only [Multiset.card_cons] at hc;omega)
termination_by u.card
decreasing_by simp_all only [Multiset.card_cons]; omega

variable {G : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

theorem assemble {χ : I → Binary G} {ψ : J → Binary G}
    (hχ : Distinct χ) (hψ : Distinct ψ)
    (inputs : Multiset (Atom V I × Atom W J))
    (hl : ∀ v, Even ((inputs.map Prod.fst).count (standard v)))
    (hr : ∀ w, Even ((inputs.map Prod.snd).count (standard w)))
    (hz : ∀ g, (inputs.map (fun p => measure χ g p.1)).sum = 0)
    (ht : ∀ g, (inputs.map (fun p => measure ψ g p.2)).sum = 0) :
    Paired (inputs.map Prod.fst) (inputs.map Prod.snd) := by
  apply pairFromCounts
  · exact goodOfTests hχ hl (fun g => by rw [Multiset.map_map];exact hz g)
  · exact goodOfTests hψ hr (fun g => by rw [Multiset.map_map];exact ht g)
  · rw [Multiset.card_map,Multiset.card_map]

end SixRows
