import KSFinalSfGain

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {i j : Key a} {S : Word}

theorem absent (h : ¬Up j i)
    (hz : ∀ k : Key a, k≠i → k≠j → flux k S=0) : incoming S i=0 := by
  by_contra h0
  obtain ⟨k,hk,hn⟩ := parent h0
  exact hn (hz k hk.ne (fun he => h (he ▸ hk)))

theorem quartet_support (hl : ∀ x∈S, live a x) (h : Makes a S) (hn : S.card=4)
    (hne : i≠j) (hi : flux i S≠0) (hj : flux j S≠0) :
    (Up i j ∨ Up j i) ∧ flux i S=flux j S ∧ |flux i S|=1 ∧
      ∀ k : Key a, k≠i → k≠j → flux k S=0 := by
  obtain ⟨hi1,hj1,hg,hz⟩ := paired hl h hn hne hi hj
  have hz' : ∀ k : Key a, k≠j → k≠i → flux k S=0 :=
    fun k hkj hki => hz k hki hkj
  rw [gain_eq,gain_eq,hi1,hj1] at hg
  suffices he : (Up i j ∨ Up j i) ∧ flux i S=flux j S from
    ⟨he.1,he.2,hi1,hz⟩
  by_cases hp : Up i j
  · refine ⟨.inl hp,?_⟩
    rw [hp.input S,absent hp.asym hz,sub_zero,abs_zero,hi1] at hg
    simp only [abs_eq_max_neg] at hg
    omega
  rw [absent hp hz',sub_zero,abs_zero,hj1] at hg
  by_cases hq : Up j i
  · refine ⟨.inr hq,?_⟩
    rw [hq.input S,hj1] at hg
    simp only [abs_eq_max_neg] at hg
    omega
  rw [absent hq hz,sub_zero,abs_zero,hi1] at hg
  omega

def Test (t : Value a) : Prop :=
  (∀ k, |t k|≤1) ∧ ∀ i j, Up i j → |t i+t j|≤1

def score (t f : Value a) := ∑ i, t i * f i

theorem score_signal (t : Value a) (S : Word) :
    score t (signal a S)=∑ k, t k * flux k S := rfl

theorem score_zero (t : Value a) : score t 0=0 := by simp [score]

theorem score_add (t f g : Value a) : score t (f+g)=score t f+score t g := by
  simp only [score,Pi.add_apply,mul_add,Finset.sum_add_distrib]

end Surface
end
end KSFinal
