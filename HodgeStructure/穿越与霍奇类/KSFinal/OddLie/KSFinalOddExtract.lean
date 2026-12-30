import KSFinalOddPair

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)


def wordSpace (P : ℕ → Prop) : Submodule ℚ A :=
  Submodule.span ℚ {x : A | ∃ s : Finset I, P s.card ∧ x=(F.word s).val}

def skew := wordSpace F fun k => k%4=2
def two := wordSpace F fun k => k=2
def even := wordSpace F fun k => k%2=0

theorem in_words {P : ℕ → Prop} (s : Finset I) (hs : P s.card) :
    (F.word s).val∈wordSpace F P :=
  Submodule.subset_span ⟨s,hs,rfl⟩

theorem words_le {P : ℕ → Prop} {R : Submodule ℚ A}
    (h : ∀ s : Finset I, P s.card → (F.word s).val∈R) :
    wordSpace F P ≤ R :=
  Submodule.span_le.mpr (by rintro _ ⟨s,hs,rfl⟩; exact h s hs)

theorem two_le : two F ≤ skew F := by
  apply words_le
  intro s hs
  exact in_words F s (by rw [hs])

theorem skew_le : skew F ≤ even F := by
  apply words_le
  intro s hs
  exact in_words F s (by omega)

variable [Fintype I] [DecidableEq I]

theorem expand {P : ℕ → Prop} [DecidablePred P] (x : A) (hx : x∈wordSpace F P) :
    ∃ c : Finset I → ℚ,
      x = ∑ s∈Finset.univ.filter (fun s : Finset I => P s.card), c s • (F.word s).val := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,hs,rfl⟩ := ha
    refine ⟨fun t => if s=t then 1 else 0,?_⟩
    simp [ite_smul,hs]
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨fun s => c s + d s,by simp only [add_smul,Finset.sum_add_distrib,← hc,← hd]⟩
  | smul r a _ ha =>
    obtain ⟨c,hc⟩ := ha
    exact ⟨fun s => r * c s,by rw [hc,Finset.smul_sum];simp only [mul_smul]⟩

theorem extract (hn : Fintype.card I%2=1) {P : ℕ → Prop}
    (hp : ∀ k, P k → k%2=0) {Q R : Submodule ℚ A} (hq : stable F Q)
    {x : A} (hx : x∈wordSpace F P) (h : x∈Q) (hr : x∉R) :
    ∃ s : Finset I, P s.card ∧ (F.word s).val∈Q ∧ (F.word s).val∉R := by
  classical
  obtain ⟨c,hc⟩ := expand F x hx
  by_contra hn'
  apply hr
  rw [hc]
  apply R.sum_mem
  intro s hs
  have hs' := (Finset.mem_filter.mp hs).2
  have hi : isolate F s x = c s • (F.word s).val := by
    rw [hc,map_sum,Finset.sum_eq_single_of_mem s hs]
    · rw [map_smul,isolate_word F hn (hp _ hs') (hp _ hs'),ite_eq_left rfl]
    intro t ht hne
    rw [map_smul,isolate_word F hn (hp _ hs') (hp _ (Finset.mem_filter.mp ht).2),
      ite_eq_right hne.symm,smul_zero]
  by_cases hz : c s = 0
  · rw [hz,zero_smul];exact R.zero_mem
  have ht : (F.word s).val∈Q :=
    (propEq.mem ⟨_,hz,hi⟩ Q).mp (isolate_mem F Q hq s _ h)
  exact R.smul_mem _ (Classical.byContradiction fun he => hn' ⟨s,hs',ht,he⟩)

end OddLie
end
end KSFinal
