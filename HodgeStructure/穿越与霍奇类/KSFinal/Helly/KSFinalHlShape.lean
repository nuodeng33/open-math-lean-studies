import KSFinalHlGlue

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {S : Word}

theorem color_of_one {z : ℤ} (h : |z|=1) : ∃ b, z=multiplier b := by
  rw [abs_eq_max_neg] at h
  rcases show z=1 ∨ z= -1 by omega with e|e
  · exact ⟨false,e⟩
  exact ⟨true,e⟩

theorem shape (hl : ∀ x∈S, live a x) (hn : S.card=4) (h : allSigns a S)
    (hh : ∃ t : Value a, Test t ∧ score t (signal a S)=1) :
    (∃ i : Key a, ∃ b, signal a S=unit i b) ∨
    ∃ i k : Key a, ∃ b, Up i k ∧ signal a S=unit i b+unit k b := by
  obtain ⟨t,_,ht⟩ := hh
  have nz : ∃ i : Key a,flux i S≠0 := by
    by_contra! h0
    rw [score_signal] at ht
    simp [h0] at ht
  obtain ⟨i,hi⟩ := nz
  have hm := four_makes hl hn h
  have h1 := (four_bound hl hm hn).2 i
  have h2 := abs_pos.mpr hi
  obtain ⟨b,hb⟩ := color_of_one (show |flux i S|=1 by omega)
  by_cases hj : ∃ k : Key a, i≠k ∧ flux k S≠0
  · right
    obtain ⟨k,hne,hk⟩ := hj
    obtain ⟨he,heq,_,hz⟩ := quartet_support hl hm hn hne hi hk
    have hu : signal a S=unit i b+unit k b := by
      funext j
      rw [signal,Pi.add_apply]
      by_cases hi' : j=i
      · subst j
        rw [unit_self,unit_other hne.symm,add_zero,hb]
      by_cases hk' : j=k
      · subst j
        rw [unit_other hne,zero_add,unit_self,← heq,hb]
      rw [unit_other (Ne.symm hi'),unit_other (Ne.symm hk'),zero_add,hz j hi' hk']
    rcases he with he|he
    · exact ⟨i,k,b,he,hu⟩
    exact ⟨k,i,b,he,hu.trans (add_comm _ _)⟩
  left
  refine ⟨i,b,?_⟩
  funext k
  rw [signal]
  by_cases hki : i=k
  · subst k
    rwa [unit_self]
  rw [unit_other hki]
  exact Classical.byContradiction fun h0 => hj ⟨k,hki,h0⟩

end Helly
end
end KSFinal
