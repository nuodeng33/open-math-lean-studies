import KSFinalIlSetup

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

def NullSlice (S : Finset ι) (k : ℕ) (f : Finset ι → M) : Prop :=
  ∀ J ⊆ S, J.card = k → f J = 0

theorem NullSlice.diff (hf : NullSlice S (k+1) f) (ha : a ∈ S) (hb : b ∈ S) :
    NullSlice ((S.erase a).erase b) k (swapD a b f) := by
  intro J hj hc
  have hn := insert_next ha (Subset.trans hj (erase_subset ..)) hc
  have hn' := insert_next hb (Subset.trans hj (erase_subset_erase _ (erase_subset ..))) hc
  rw [swapD, (branch_arg hj).1, (branch_arg hj).2, hf _ hn.1 hn.2, hf _ hn'.1 hn'.2,
    sub_self]

lemma diff_val (hf : Tests P S (k+1) f) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {J : Finset ι} (hj : J ⊆ (S.erase a).erase b) (hc : J.card = k) :
    f (insert a J) - f (insert b J) ∈ shift P 0 := by
  have h := (hf.2 a ha b hb hab).eval hj hc
  rwa [swapD, (branch_arg hj).1, (branch_arg hj).2] at h

lemma low_value (hf : Tests P S (k+1) f) (hu : u ∈ S)
    (hz : NullSlice (S.erase u) (k+1) f) (hb : 2*(k+1) ≤ S.card)
    {J : Finset ι} (hj : J ⊆ S.erase u) (hc : J.card = k) :
    branch u f J ∈ shift P 0 := by
  have hlt : J.card < (S.erase u).card := by
    have h := card_erase_add_one hu
    omega
  obtain ⟨b, hbe, hbj⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hbu,hbs⟩ := mem_erase.mp hbe
  have he : J ⊆ (S.erase u).erase b := by
    intro x hx
    exact mem_erase.mpr ⟨by intro h; exact hbj (h ▸ hx), hj hx⟩
  have h := diff_val hf hu hbs hbu.symm he hc
  have hn := insert_next hbe he hc
  rwa [hz _ hn.1 hn.2, sub_zero] at h

lemma high_value (hf : Tests P S (k+1) f) (hu : u ∈ S)
    (hz : NullSlice (S.erase u) k (branch u f))
    {J : Finset ι} (hj : J ⊆ S.erase u) (hc : J.card = k+1) :
    f J ∈ shift P 0 := by
  obtain ⟨b,hbj⟩ := card_pos.mp (by omega : 0 < J.card)
  obtain ⟨hbu,hbs⟩ := mem_erase.mp (hj hbj)
  have he : J.erase b ⊆ (S.erase b).erase u := by
    rw [erase_right_comm]
    exact erase_subset_erase _ hj
  have hk : (J.erase b).card = k := by
    have h := card_erase_add_one hbj
    omega
  have hd := diff_val hf hbs hu hbu he hk
  have hz' : f (insert u (J.erase b)) = 0 := hz _ (Subset.trans (erase_subset ..) hj) hk
  rwa [hz', sub_zero, insert_erase hbj] at hd

end IntegralLimit
end KSFinal
