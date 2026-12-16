import ParityUpward

/-! One injection lemma for all three forced sign comparisons, allowing
either the ordinary mirror (c,p) or the shifted mirror (c+1,p+1). -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset
abbrev Site := Datum L
def swapped (d : ℕ) (i j : Site) := p j = c i+d ∧ c j = p i+d

theorem swap_exists (i : Site) {d : ℕ}
    (hc : c i + d ≤ L) (hp : 1 ≤ p i + d) (hp' : p i + d ≤ L) :
    ∃ j : Site, swapped d i j := by
  exact (encoding_bijective _ _ hc hp hp'
    (fun h => (encoded i).2.2.2.1 (Nat.add_right_cancel h).symm)).exists

theorem swap_inj {d : ℕ} {i j k : Site} (hi : swapped d i j) (hk : swapped d k j) :
    i = k := by
  have en := encoded i
  exact (encoding_bijective _ _ en.1 en.2.1 en.2.2.1 en.2.2.2.1).unique
    (show p i = p i ∧ c i = c i from ⟨rfl,rfl⟩)
    ⟨Nat.add_right_cancel (hk.2.symm.trans hi.2), Nat.add_right_cancel (hk.1.symm.trans hi.1)⟩

private theorem sum_weak_inj {ι : Type} [DecidableEq ι] (P N : Finset ι)
    (f g : ι → ℝ) (s : ι → ι) (hs : ∀ i ∈ P, s i ∈ N ∧ f i ≤ g (s i))
    (hi : Set.InjOn s (↑P : Set ι)) (hn : ∀ j ∈ N, 0 ≤ g j) :
    ∑ i ∈ P, f i ≤ ∑ j ∈ N, g j := by
  calc
    _ ≤ ∑ i ∈ P, g (s i) := sum_le_sum fun i h => (hs i h).2
    _ = ∑ j ∈ P.image s, g j := (sum_image hi).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => hn j hj)
      intro j hj
      obtain ⟨i,h,rfl⟩ := mem_image.mp hj
      exact (hs i h).1

theorem swap_sum (d : ℕ) (P N : Finset Site) (f g : Site → ℝ)
    (hn : ∀ j ∈ N, 0 ≤ g j)
    (hs : ∀ i ∈ P, ∃ j ∈ N, swapped d i j ∧ f i ≤ g j) :
    ∑ i ∈ P, f i ≤ ∑ j ∈ N, g j := by
  choose! s h using hs
  apply sum_weak_inj P N f g s _ _ hn
  · exact fun i hi => ⟨(h i hi).1, (h i hi).2.2⟩
  · intro i hi k hk eq
    apply swap_inj (h i hi).2.1
    rw [eq]
    exact (h k hk).2.1

def positive : Finset Site := univ.filter (fun i => p i < c i)
def negative : Finset Site := univ.filter (fun i => c i < p i)

theorem pos_iff {i : Site} : i ∈ positive ↔ p i < c i := by
  simp only [positive,mem_filter,mem_univ,true_and]
theorem neg_iff {i : Site} : i ∈ negative ↔ c i < p i := by
  simp only [negative,mem_filter,mem_univ,true_and]

theorem signed_sum (f : Site → ℝ) :
    ∑ i : Site, label i * f i = (∑ i ∈ positive, f i) - ∑ i ∈ negative, f i := by
  rw [positive,negative,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
  · rw [label,if_pos h,if_pos h,if_neg h.not_gt,one_mul,sub_zero]
  · rw [label,if_neg h.not_gt,if_neg h.not_gt,if_pos h,neg_one_mul,zero_sub]

attribute [local irreducible] positive negative

def zeroSite : Site := (⟨826, by decide⟩,⟨0,by decide⟩)

private theorem zsite : p zeroSite = 0 ∧ c zeroSite = 1 := by decide

theorem neg_weight {i : Site} (hi : i ∈ negative) :
    weight eps i = eps / (L:ℝ)^2 := by
  have h0 : i.1.val ≠ 0 := by
    intro h
    have h' := (encoded i).2.2.2.2.mp h
    exact ((neg_iff (i := i)).mp hi).not_ge ((encoded i).1.trans h'.ge)
  rw [weight,if_neg h0,zero_add]

theorem mirror_balance_obstruction {u : Hidden} (hm : u.2.1 ≤ u.2.2)
    (hz : 0 < u.1 + u.2.2) : ¬ balanced u := by
  let v : Site → ℝ := fun i => weight eps i * max (g u i) 0
  have hv (i : Site) : 0 ≤ v i :=
    mul_nonneg (weight_pos input.2.2.1 input.2.2.2.1.le i).le (le_max_right _ _)
  have z : zeroSite ∈ positive := (pos_iff (i := zeroSite)).mpr (by rw [zsite.1,zsite.2]; decide)
  have h0 : 0 < v zeroSite := by
    apply mul_pos (weight_pos input.2.2.1 input.2.2.2.1.le _)
    apply lt_max_of_lt_left
    simp only [g,gate,x,zsite.1,zsite.2,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero]
    exact hz
  have hs : (∑ i ∈ negative, v i) ≤ ∑ j ∈ positive.erase zeroSite, v j := by
    apply swap_sum 0 _ _ _ _ (fun j _ => hv j)
    intro i hi
    have hp := (neg_iff (i := i)).mp hi
    have he := encoded i
    obtain ⟨j,hj⟩ := swap_exists i (d:=0) he.2.2.1 (he.2.1.trans hp.le) he.1
    obtain ⟨hjp,hjc⟩ := hj
    simp only [Nat.add_zero] at hjp hjc
    have hne : j ≠ zeroSite := by
      intro h
      rw [h,zsite.1] at hjp
      exact (Nat.ne_of_lt he.2.1) hjp
    refine ⟨j, mem_erase.mpr ⟨hne,(pos_iff (i := j)).mpr (by rw [hjp,hjc];exact hp)⟩, ⟨hjp,hjc⟩,?_⟩
    have hw : weight eps i ≤ weight eps j := by rw [neg_weight hi]; exact weight_lb input.2.2.2.1.le j
    have hgt : g u i ≤ g u j := by
      have heq := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (Nat.cast_le.mpr hp.le : (c i:ℝ) ≤ p i))
      simp only [g,x,gate,hjp,hjc]
      linarith
    exact mul_le_mul hw (max_le_max hgt le_rfl) (le_max_right _ _) (weight_pos input.2.2.1 input.2.2.2.1.le j).le
  have hlt : ∑ i : Site, label i * v i > 0 := by
    rw [signed_sum,← add_sum_erase _ _ z]
    linarith
  intro h
  have hs' : (∑ i : Site, label i * v i) = 0 := by
    apply Eq.trans _ h
    apply sum_congr rfl
    intro i _
    unfold v; ring
  exact hlt.ne' hs'

end MAIS.CoinLine.Parity
