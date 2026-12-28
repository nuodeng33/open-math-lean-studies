import ReselectFamily

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}

def target (A : ℕ → Set (ℕ → ℕ)) (Q : ℕ) := sSup (best A '' Set.Ici Q)

theorem cheap_le (hf : f ∈ A n) : cheapest A n ≤ bill f n :=
  Nat.sInf_le ⟨_,hf,rfl⟩

theorem best_le (hf : f ∈ A n) : best A n ≤ rate f n := by
  apply csInf_le _ (show rate f n ∈ (fun f => rate f n) '' A n from ⟨f,hf,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨g,_,rfl⟩
  exact rate_nn _ _

theorem cut_rate {g : ℕ → ℕ} (h : ∀ j ≤ n, g j = f j) :
    rate g n = rate f n := by
  unfold rate
  apply Finset.sup'_congr _ rfl
  intro i hi
  rw [h _ (Nat.le_of_lt_succ (mem_range.mp hi))]

namespace Family

theorem mono (h : Family A Q L D) (hn : Q ≤ n) (hm : n ≤ m) : best A n ≤ best A m := by
  obtain ⟨g,hg,hg'⟩ := h.winner (hn.trans hm)
  obtain ⟨f,hf,he⟩ := h.cut _ hn _ hm g hg
  rw [hg']
  apply (best_le hf).trans
  rw [cut_rate he]
  exact rate_le _ _ (fun i hi => le_rate _ (hi.trans hm))

theorem bounded (h : Family A Q L D) : BddAbove (best A '' Set.Ici Q) := by
  refine ⟨(D:ℝ),?_⟩
  rintro _ ⟨n,hn,rfl⟩
  obtain ⟨f,hf⟩ := h.live _ hn
  apply (best_le hf).trans
  apply rate_le
  intro i hi
  rcases i.eq_zero_or_pos with e|e
  · simp [e]
  apply (div_le_iff₀ (Nat.cast_pos.mpr e)).mpr
  exact_mod_cast h.cap _ hn f hf i hi

theorem never (h : Family A Q L D) (hn : Q ≤ n) : best A n < target A Q := by
  obtain ⟨m,hm,he⟩ := h.improve _ hn
  obtain ⟨f,hf,hv⟩ := h.winner (hn.trans hm)
  obtain ⟨g,hg,hg'⟩ := h.cut n hn m hm f hf
  have ht := best_le hg
  rw [cut_rate hg'] at ht
  exact (ht.trans_lt (he _ hf)).trans_le
    (hv.ge.trans (le_csSup h.bounded ⟨m,hn.trans hm,rfl⟩))

theorem nonneg (h : Family A Q L D) (hn : Q ≤ n) : 0 ≤ best A n := by
  obtain ⟨f,_,hh⟩ := h.winner hn
  rw [hh]
  exact rate_nn _ _

theorem tail (h : Family A Q L D) :
    ∃ j p, Tail (best A) j p Q L (target A Q) := by
  have hh (n : ℕ) : ∃ i y : ℕ, Q ≤ n →
      (0 < i ∧ i ≤ n ∧ n < i+L) ∧ best A n*i = y := by
    by_cases hn : Q ≤ n
    · obtain ⟨f,hf,hw⟩ := h.winner hn
      obtain ⟨i,hi,h1,h2,h3⟩ := h.late _ hn _ hf
      exact ⟨i,f i,fun _ => ⟨⟨hi,h1,h2⟩,by rw [hw,h3]⟩⟩
    exact ⟨0,0,fun hx => (hn hx).elim⟩
  choose j p hp using hh
  refine ⟨j,p,h.positive,(h.nonneg le_rfl).trans_lt (h.never le_rfl),
    fun _ hn => h.nonneg hn, fun _ hn _ hm => h.mono hn hm,fun _ hn => h.never hn,
    ?_,fun i hi => (hp i hi).1,fun i hi => (hp i hi).2⟩
  intro x hx
  have he : (best A '' Set.Ici Q).Nonempty := ⟨_,Q,Set.mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨_,⟨n,hn,rfl⟩,hi⟩ := exists_lt_of_lt_csSup he hx
  exact ⟨n,hn,hi⟩
end Family

end Reselection
end
