module

public import HistoryIndex.Insertion

/-! The chronological classification including constant products and overshoots. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

variable {j a b : ℕ} {h : History} {p : Poly}

theorem short_eq (pr : Tagged h p) (len : h.length ≤ 5) : h=doubles 1 5 := by
  have bound := pr.1.bound inputs_bound
  have eq : h.length=5 := by
    by_contra bad
    have lt := Nat.pow_lt_pow_right (by decide : 1<2) (show h.length<5 by omega)
    have := pr.2
    omega
  have pure := forced pr.1 inputs_bound (by rw [eq,pr.2]; decide)
  rwa [eq] at pure

theorem cut_extra (cut : Cut (inputs ℝ) h p) (deg : p.natDegree=32) (len : h.length=6) :
    ∃ j a b, Extra j a b ∧ h=delayed j a b := by
  obtain ⟨l,r,U,f,g,eq,left,hf,hg,ord,right,case'⟩ := cut
  rw [eq,List.length_append,List.length_cons] at len
  have finish (hl : l=doubles 1 l.length) (hr : r=doubles (2^l.length) r.length)
      (hcase : f.natDegree+g.natDegree ≤ 2^l.length ∨ l.length=5) :
      ∃ j a b, Extra j a b ∧ h=delayed j a b := by
    have left' : Walk (inputs ℝ) (doubles 1 l.length) U := hl ▸ left
    refine ⟨l.length,_,_,⟨⟨by omega,ord,available_of_mem left' hf,available_of_mem left' hg⟩,
      hcase⟩,eq.trans ?_⟩
    unfold delayed
    rw [show 5-l.length=r.length by omega]
    exact congrArg₂ List.append hl (congrArg (List.cons _) hr)
  rcases case' with low|⟨rfl,hp⟩
  · obtain ⟨hl,hr⟩ := prefix_forced left right deg (by omega) low
    obtain ⟨z,hz,he⟩ := low
    have bound := left.bound inputs_bound z hz
    exact finish hl hr (.inl (he.trans (by simpa using bound)))
  · have hl : l.length=5 := by simp only [List.length_nil] at len; omega
    refine finish ?_ rfl (.inr hl)
    exact forced ⟨U,left,hp⟩ inputs_bound (by rw [hl,deg]; decide)

def Admissible (h : History) : Prop :=
  h=doubles 1 5 ∨ h∈catalogue ∨ ∃ j a b, Extra j a b ∧ h=delayed j a b

theorem exhaust (pr : Tagged h p) (len : h.length ≤ 6) : Admissible h := by
  rcases len.eq_or_lt with he|hl
  · rcases inspect pr he with st|cut
    · exact .inr (.inl st)
    · exact .inr (.inr (cut_extra cut pr.2 he))
  exact .inl (short_eq pr (by omega))

theorem five_witness : Tagged (doubles 1 5) (X^32) := by
  have hx : (X^1 : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
  obtain ⟨W,run,mem⟩ := powers_preserved hx 5
  exact ⟨⟨W,run,mem 5 le_rfl⟩,natDegree_X_pow _⟩

theorem Admissible.witness (ok : Admissible h) : Tagged h (X^32) := by
  rcases ok with rfl|st|⟨j,a,b,hfit,rfl⟩
  · exact five_witness
  · exact catalogue_witness st
  exact hfit.toFits.witness

theorem Admissible.length (ok : Admissible h) : h.length ≤ 6 := by
  rcases ok with rfl|st|⟨j,a,b,hfit,rfl⟩
  · rw [doubles_length]; decide
  · exact (catalogue_iff.mp st).1.le
  rw [delayed,List.length_append,List.length_cons,doubles_length,doubles_length]
  have := hfit.pos
  omega

theorem admissible_iff :
    Admissible h ↔ h.length ≤ 6 ∧ (programImage h).Nonempty := by
  rw [programImage_eq]
  constructor
  · intro ok
    exact ⟨ok.length,_,_,ok.witness,rfl⟩
  · rintro ⟨len,_,_,pr,rfl⟩
    exact exhaust pr len

end
end MultiplicationBudget.Histories.Index
