module

public import LogRank.ProfileColors

/-! A cardinal bound without a shattering theorem for total
words. All families in this argument consist of partial words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Profile

open Finset
variable {X : Type} {m d n : ℕ} {S T : Finset X}
    {P : X → Fin m → Bool → Prop} {i : Fin m} {D : Finset (Fin m)}

def small (m d : ℕ) : Finset (Finset (Fin m)) :=
  univ.filter fun s => s.card ≤ d

theorem small_size (m d : ℕ) : (small m d).card ≤ (m+1)^d := by
  induction d with
  | zero =>
    have he : small m 0 = {∅} := by ext; simp [small]
    rw [he,card_singleton,pow_zero]
  | succ d ih =>
    let U (i : Fin m) := (small m d).image (insert i)
    have he : small m (d+1) ⊆ insert ∅ (univ.biUnion U) := by
      intro s hs
      by_cases ht : s = ∅
      · exact mem_insert.mpr (Or.inl ht)
      obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp ht
      have hh : (s.erase i).card ≤ d := by
        have hu := (mem_filter.mp hs).2
        rw [card_erase_of_mem hi]
        omega
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_image.mpr ⟨s.erase i,mem_filter.mpr ⟨mem_univ _,hh⟩,
          insert_erase hi⟩⟩))
    have hc := card_biUnion_le_card_mul univ U ((m+1)^d)
      (fun _ _ => card_image_le.trans ih)
    rw [card_univ,Fintype.card_fin] at hc
    apply (card_le_card he).trans
    apply (card_insert_le _ _).trans
    rw [pow_succ',Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add hc (Nat.one_le_pow _ _ (by omega))

theorem color_vc (h : Consistent P) (hv : ∀ D, Shattered P S D → D.card ≤ d) :
    ∃ p : X → Code m (height (m+1)*d+1),
      ∀ x ∈ S, ∀ y ∈ S, p x = p y → Compatible P x y := by
  apply color h
  have he : family P S ⊆ small m d :=
    fun D hd => mem_filter.mpr ⟨mem_univ _,hv D (mem_family.mp hd)⟩
  apply ((card_le_card he).trans (small_size _ _)).trans_lt
  apply (Nat.pow_le_pow_left (lt_two_height (m+1)).le d).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end LogRank.Profile
