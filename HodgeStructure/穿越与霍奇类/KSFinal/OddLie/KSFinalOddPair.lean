import KSFinalOddFilter

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)

theorem generator_square (i k : I) (h : i≠k) :
    F.E i*F.E k*(F.E i*F.E k) = (-(F.ν i*F.ν k)) • (1:A) := by
  rw [← mul_assoc,mul_assoc (F.E i) (F.E k),F.anti k i h.symm,mul_neg,neg_mul,
    ← mul_assoc,F.sq,smul_mul_assoc,one_mul,smul_mul_assoc,F.sq,smul_smul,neg_smul]

theorem double_ad (i k : I) (h : i≠k) (x : A) :
    let g := F.E i*F.E k
    g*(g*x-x*g)-(g*x-x*g)*g =
      (2 * -(F.ν i*F.ν k)) • (x - F.τ i (F.τ k x)) := by
  let g := F.E i*F.E k
  let c := -(F.ν i*F.ν k)
  have he : g*g=c • (1:A) := generator_square F i k h
  have ha : F.τ i (F.τ k x)*g=g*x := by
    unfold g
    rw [← mul_assoc,F.shift,mul_assoc,F.shift,mul_assoc]
  change g*(g*x-x*g)-(g*x-x*g)*g=(2*c) • (x-F.τ i (F.τ k x))
  rw [mul_sub,sub_mul,← mul_assoc g g,he,smul_mul_assoc,one_mul,mul_assoc x g g,
    he,mul_smul_comm,mul_one,← mul_assoc g x g,← ha,mul_assoc _ g g,he,mul_smul_comm,mul_one,
    mul_smul,two_smul,smul_sub]
  abel


def conjugate (p : I × I) : Module.End ℚ A := F.τ p.1 * F.τ p.2

theorem conjugate_mem (Q : Submodule ℚ A) (hq : stable F Q) (p : I × I)
    (x : A) (hx : x∈Q) : conjugate F p x∈Q := by
  obtain ⟨i,k⟩ := p
  change F.τ i (F.τ k x)∈Q
  by_cases he : i=k
  · subst k;rw [F.τ_involution];exact hx
  have ht := hq i k he _ (hq i k he x hx)
  rw [double_ad F i k he x] at ht
  have hc : 2 * -(F.ν i*F.ν k) ≠ 0 :=
    mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero (F.nz i) (F.nz k)))
  have hu := Q.smul_mem (2 * -(F.ν i*F.ν k))⁻¹ ht
  rw [inv_smul_smul₀ hc] at hu
  simpa using Q.sub_mem hx hu

variable [Fintype I] [DecidableEq I]

def pairLabels (s : Finset I) :=
  Finset.univ.filter fun p : I×I => ¬(p.1∈s ↔ p.2∈s)

theorem pairLabels_eq (s t : Finset I) (h : pairLabels s=pairLabels t) (i k : I) :
    (i∈s ↔ k∈s) ↔ (i∈t ↔ k∈t) := by
  have he : (i,k)∈pairLabels s ↔ (i,k)∈pairLabels t := by rw [h]
  simp only [pairLabels,Finset.mem_filter,Finset.mem_univ,true_and] at he
  tauto

theorem pairLabels_injective (hn : Fintype.card I % 2=1)
    {s t : Finset I} (hs : s.card%2=0) (ht : t.card%2=0) (h : pairLabels s=pairLabels t) :
    s=t := by
  by_contra ne
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, i∈s ↔ i∈t from fun he => ne (Finset.ext he))
  have he : t=sᶜ := by
    ext k
    rw [Finset.mem_compl]
    have hh := pairLabels_eq s t h i k
    tauto
  rw [he,Finset.card_compl] at ht
  have := Finset.card_le_univ s
  omega

theorem word_pairs (s : Finset I) (hs : s.card%2=0) :
    signs (conjugate F) (pairLabels s) (F.word s).val := by
  rintro ⟨i,k⟩
  change F.τ i (F.τ k (F.word s).val) = _
  by_cases hi : i∈s <;> by_cases hk : k∈s <;>
    simp [F.word_sign,Family.label,hs,pairLabels,hi,hk]

def isolate (s : Finset I) := part (conjugate F) (pairLabels s)

theorem isolate_mem (Q : Submodule ℚ A) (hq : stable F Q) (s : Finset I)
    (x : A) (hx : x∈Q) : isolate F s x∈Q :=
  part_mem (conjugate F) Q (conjugate_mem F Q hq) _ x hx

theorem isolate_word (hn : Fintype.card I % 2=1)
    {s t : Finset I} (hs : s.card%2=0) (ht : t.card%2=0) :
    isolate F s (F.word t).val = if s=t then (F.word t).val else 0 := by
  rw [isolate,part_eigen _ _ _ _ (word_pairs F t ht)]
  have he : pairLabels s=pairLabels t ↔ s=t :=
    ⟨pairLabels_injective hn hs ht,fun h => by rw [h]⟩
  simp only [he]

end OddLie
end
end KSFinal
