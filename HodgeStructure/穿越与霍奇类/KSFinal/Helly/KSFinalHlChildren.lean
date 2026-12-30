import KSFinalHlPropagate

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {R : ι→Ask a} {I : Finset ι} {k i : Key a} {b s : Bool} {x y : ℤ}

def Match (R : ι→Ask a) (I : Finset ι) (i k : Key a) (x y : ℤ) :=
  |x+y|≤1 ∧ ∀ b, Marked R I i k b → x+y=multiplier b

theorem blank (h : ∀ b, ¬Pin R I k b) : Allow R I k 0 := by
  refine ⟨by norm_num,fun b hb => (h b hb).elim,?_⟩
  intro b _
  cases b <;> decide

theorem default_value (hl : Local R I) (k : Key a) :
    ∃ y : ℤ, Allow R I k y ∧ (y=0 ∨ ∃ b, Pin R I k b ∧ y=multiplier b) := by
  by_cases h : ∃ b, Pin R I k b
  · obtain ⟨b,hb⟩ := h
    exact ⟨_,hb.choose hl,.inr ⟨b,hb,rfl⟩⟩
  exact ⟨0,blank (fun b hb => h ⟨b,hb⟩),.inl rfl⟩

theorem give_child (hl : Local R I) (hp : Up i k) (h : Marked R I i k b)
    (hx : Allow R I i 0) : Allow R I k (multiplier b) := by
  refine ⟨(color_abs b).le,?_,?_⟩
  · intro s hs
    by_cases he : s=b
    · rw [he]
    have ht : s=(!b) := by cases s <;> cases b <;> simp at he ⊢
    exact (h.no_reverse hl (ht ▸ hs)).elim
  intro s hs
  by_cases he : s=b
  · rw [he];exact different b
  have ht : s=(!b) := by cases s <;> cases b <;> simp at he ⊢
  have h0 := hx.2.1 b (h.upgrade hp (ht ▸ hs))
  cases b <;> simp [multiplier] at h0

theorem give_parent (hl : Local R I) (hp : Up i k) (h : Marked R I i k b)
    (hx : Allow R I i (multiplier b)) : Allow R I k 0 := by
  apply blank
  intro s hs
  by_cases he : s=b
  · subst s
    have hn := hx.2.2 (!b) (hs.parent hp)
    rw [Bool.not_not] at hn
    exact hn rfl
  have ht : s=(!b) := by cases s <;> cases b <;> simp at he ⊢
  exact h.no_reverse hl (ht ▸ hs)

end Helly
end
end KSFinal
