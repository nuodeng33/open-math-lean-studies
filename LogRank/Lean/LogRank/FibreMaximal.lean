module

public import LogRank.FibreSumset

/-! Maximality leaves at most one additional coordinate per endpoint after all tests are frozen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {M : Model g a} {t w : Fin k → Fin q × X}

def Works (M : Model g a) (k : ℕ) :=
  ∃ (S : Finset B) (t w : Fin k → Fin q × X), Pair M S t w

theorem works_zero (M : Model g a) : Works M 0 := by
  let t : Fin 0 → Fin q × X := Fin.elim0
  have hi : Function.Injective (key t) := fun i => Fin.elim0 i
  exact ⟨∅,t,t,card_empty.le,Model.Fits.zero M,Model.Fits.zero M,hi,hi,by simp [axes]⟩

theorem best (M : Model g a) [Fintype X] :
    ∃ k ≤ 3*a, Works M k ∧ ¬ Works M (k+1) := by
  let K := (Finset.range (3*a+1)).filter (Works M)
  have hn : K.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),works_zero M⟩⟩
  have ht := mem_filter.mp (max'_mem K hn)
  refine ⟨K.max' hn,Nat.le_of_lt_succ (mem_range.mp ht.1),ht.2,fun hw => ?_⟩
  have h : K.max' hn + 1 ≤ 3*a := by
    obtain ⟨_,_,_,hp⟩ := hw
    exact hp.short
  exact Nat.not_succ_le_self _ (le_max' K _ (mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le h),hw⟩))

theorem fitted (h : Pair M S t w) (hm : ¬ Works M (k+1)) (z : B) (hq : 0 < q) :
    ∃ (j : Fin q) (F : Fin q × X → ℝ), F ∈ M.bank S ∧
      ∀ i ∉ axes t ∪ axes w, i ≠ j → ∀ x, F (i,x) = M.d z (i,x) := by
  obtain ⟨F,hF,hf⟩ := h.left (fun i => M.d z (t i))
  obtain ⟨G,hG,hg⟩ := h.right (fun i => M.d z (w i))
  by_cases hn : ∃ b, unused t w b ∧ F b ≠ M.d z b
  · obtain ⟨b,hb,hne⟩ := hn
    refine ⟨b.1,G,hG,fun i hi he x => ?_⟩
    by_contra hx
    exact hm ⟨_,_,_,h.add hb (d := (i,x)) hi he (h.left.extend hF hf hne)
      (h.right.extend hG hg hx)⟩
  exact ⟨⟨0,hq⟩,F,hF,fun i hi _ x => of_not_not (fun hx => hn ⟨(i,x),hi,hx⟩)⟩

end LogRank.Fibre
