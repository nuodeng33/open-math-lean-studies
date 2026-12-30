import KSFinalUniqueWeight

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)
include hf hn hd

/-- Exact cost and exact solvability at every scalar parameter. The target
    is the original eight-axis projector throughout. -/
theorem weight_law [DecidableEq K] (j : I) (a : K) :
    ((∃ p, solves F C hc j a p) ↔
      ¬ (a = -15 ∨ a = -13 ∨ a = -11 ∨ a = -9 ∨ a = 1)) ∧
    ((∃ p, solves F C hc j a p) →
      exactCost C hc ((eraseAxis F j).proj (tr K N)) (weighted F C j a)
        (rootsFor a).toFinset.card) := by
  have h (p : Polynomial K) : solves F C hc j a p ↔
      p.eval (44+2*a) = 1 ∧ ∀ t ∈ rootsFor a, p.eval t = 0 :=
    (mode_criterion F C hc hf hn hd j a p).trans (interpolation a p)
  have hnz (p : Polynomial K) (hp : solves F C hc j a p) : 44+2*a ∉ rootsFor a := by
    intro hm
    obtain ⟨h0,hr⟩ := (h p).mp hp
    exact one_ne_zero (h0.symm.trans (hr _ hm))
  constructor
  · rw [← collisions]
    constructor
    · rintro ⟨p,hp⟩
      exact hnz p hp
    · intro ha
      obtain ⟨p,hp,_⟩ := interpolation_upper (44+2*a) (rootsFor a) ha
      exact ⟨p,(h p).mpr hp⟩
  · rintro ⟨p,hp⟩
    obtain ⟨q,hq,hdeg⟩ := interpolation_upper _ _ (hnz p hp)
    refine ⟨⟨q,(h q).mpr hq,hdeg⟩,?_⟩
    intro r hr
    exact interpolation_lower _ _ _ ((h r).mp hr)

theorem degree_four_iff (j : I) (a : K) :
    (∃ p : Polynomial K, solves F C hc j a p ∧ p.natDegree ≤ 4) ↔ a = -1 := by
  classical
  have h := weight_law F C hc hf hn hd j a
  constructor
  · rintro ⟨p,hp,hle⟩
    have he : ∃ q, solves F C hc j a q := ⟨p,hp⟩
    have hc' : (rootsFor a).toFinset.card ≤ p.natDegree := (h.2 he).2 p hp
    exact (few_roots a (hc'.trans hle)).resolve_right
      (fun h1 => (h.1.mp he) (.inr (.inr (.inr (.inr h1)))))
  · intro ha
    subst a
    have hv := h.1.mpr (by norm_num)
    obtain ⟨p,hp,hd'⟩ := (h.2 hv).1
    rw [roots_at_negative] at hd'
    exact ⟨p,hp,hd'.le⟩

/-- Keeping the natural ninth axis at weight +1 merges the two output
    signals. Reversing its sign at weight -1 uniquely minimizes the degree
    over all weights. Removing it costs eight. -/
theorem unique_switch (j : I) :
    let P := (eraseAxis F j).proj (tr K N)
    exactCost C hc P (weighted F C j 0) 8 ∧
    (¬ ∃ p : Polynomial K, solves F C hc j 1 p) ∧
    exactCost C hc P (weighted F C j (-1)) 4 ∧
    (∀ (a : K) (p : Polynomial K), solves F C hc j a p → 4 ≤ p.natDegree) ∧
    (∀ a : K, (∃ p : Polynomial K, solves F C hc j a p ∧ p.natDegree = 4) ↔ a = -1) := by
  classical
  have hz := (ambient_gain F C hc hf hn hd j).1
  have hp := weight_law F C hc hf hn hd j 1
  have hm := weight_law F C hc hf hn hd j (-1)
  have hm' := hm.2 (hm.1.mpr (by norm_num))
  rw [roots_at_negative] at hm'
  refine ⟨?_,fun h => hp.1.mp h (by simp),hm',?_,?_⟩
  · rw [weighted,zero_smul,add_zero]
    exact hz
  · intro a p h
    have h0 := (weight_law F C hc hf hn hd j a).2 ⟨p,h⟩
    have h1 := Finset.card_le_card (base_subset a)
    rw [even_card] at h1
    exact h1.trans (h0.2 p h)
  · intro a
    constructor
    · rintro ⟨p,h,t⟩
      exact (degree_four_iff F C hc hf hn hd j a).mp ⟨p,h,t.le⟩
    · intro ha
      subst a
      exact hm'.1

end Forms
end
end KSFinal
