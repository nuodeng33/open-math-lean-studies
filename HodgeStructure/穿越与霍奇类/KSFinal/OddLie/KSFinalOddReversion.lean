import KSFinalOddGramMixed

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)


theorem even_sign (k : ℕ) (hk : k%2=0) :
    Family.revSign ℚ k = if k%4=2 then -1 else 1 := by
  by_cases hz : k=0
  · subst k;norm_num [Family.revSign]
  have he : k*(k-1)/2 = (k-1)*(k/2) := by
    have hh : k=2*(k/2) := by omega
    conv_lhs => lhs;lhs;rw [hh]
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2),mul_comm]
  rw [Family.revSign,he,pow_mul,(Nat.odd_iff.mpr (show (k-1)%2=1 by omega)).neg_one_pow]
  split
  · exact (Nat.odd_iff.mpr (by omega : k/2%2=1)).neg_one_pow
  exact (Nat.even_iff.mpr (by omega : k/2%2=0)).neg_one_pow

variable (J : Adjoint ℚ A) (ε : ℚ) (hε : ε*ε=1)
  (hf : ∀ i, J.ρ (F.E i)=ε • F.E i)

include hf in
theorem signed_reverse (l : List I) (hl : l.Nodup) :
    J.ρ (F.letters l).val = (ε^l.length * Family.revSign ℚ l.length) • (F.letters l).val := by
  induction l with
  | nil =>
    have h1 : J.ρ 1 = 1 := by
      have h := J.reverse (1 : A) (J.ρ 1)
      rw [one_mul,J.involutive,one_mul] at h
      exact h.symm
    simp [Family.letters_nil,Family.revSign,h1]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hlen : (l.length+1)*(l.length+1-1)/2 = l.length*(l.length-1)/2+l.length := by
      have h : (l.length + 1) * l.length = 2*l.length + l.length*(l.length-1) := by
        cases l with
        | nil => simp
        | cons a xs => simp only [List.length_cons,Nat.add_sub_cancel]; ring
      rw [Nat.add_sub_cancel,h]
      omega
    rw [F.letters_cons,J.reverse,hf,ih ht,smul_mul_assoc,mul_smul_comm,F.letters_swap i l hi,
      smul_smul,smul_smul,List.length_cons,Family.revSign,Family.revSign,hlen,pow_add,pow_add]
    congr 1
    ring

include hf hε in
theorem even_reverse (s : Finset I) (hs : s.card%2=0) :
    J.ρ (F.word s).val=if s.card%4=2 then -(F.word s).val else (F.word s).val := by
  have ha : ε^s.card=1 := by
    conv_lhs => rhs;rw [show s.card=2*(s.card/2) by omega]
    rw [pow_mul,pow_two,hε,one_pow]
  rw [Family.word,signed_reverse F J ε hf _ s.nodup_toList,Finset.length_toList,ha,one_mul,
    even_sign _ hs]
  split <;> simp

def negative (U : Submodule ℚ A) (J : Adjoint ℚ A) : Submodule ℚ A :=
  U ⊓ LinearMap.ker (J.ρ+1)

include hf hε in
theorem from_adjoint : negative (even F) J = skew F := by
  apply le_antisymm
  · have hm : even F ≤ (skew F).comap (1-J.ρ) := by
      apply words_le
      intro s hs
      rw [Submodule.mem_comap,LinearMap.sub_apply,one_apply_eq_self,even_reverse F J ε hε hf s hs]
      split
      next h =>
        have hh : (F.word s).val∈skew F := in_words F s h
        exact (skew F).sub_mem hh ((skew F).neg_mem hh)
      rw [sub_self]
      exact (skew F).zero_mem
    intro x hx
    have he := LinearMap.mem_ker.mp hx.2
    rw [LinearMap.add_apply,one_apply_eq_self,add_eq_zero_iff_eq_neg] at he
    have hu := hm hx.1
    rw [Submodule.mem_comap,LinearMap.sub_apply,one_apply_eq_self,he,sub_neg_eq_add,
      ← two_smul ℚ] at hu
    exact (propEq.mem ⟨2,by norm_num,rfl⟩ (skew F)).mp hu
  apply le_inf (skew_le F)
  apply words_le
  intro s hs
  rw [LinearMap.mem_ker,LinearMap.add_apply,one_apply_eq_self,
    even_reverse F J ε hε hf s (by omega),ite_eq_left hs,neg_add_cancel]

end OddLie
end
end KSFinal
