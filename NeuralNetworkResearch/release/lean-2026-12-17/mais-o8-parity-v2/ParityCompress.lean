import ParityCone

/-! At a nonzero hidden limit the tied sites lie on one affine line.
    One slope sign and the count of positive sites in a one-dimensional
    grid therefore encode the whole mask locally. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset
open scoped Topology

abbrev Stamp := Bool × Fin (L+2)

private def cut (a b : ℝ) := (univ : Finset (Fin (L+1))).filter
  (fun j => 0 < a + b*j.val)

private def stamp (a b : ℝ) : Stamp :=
  (decide (0 ≤ b), ⟨(cut a b).card, Nat.lt_succ_of_le (by
    simpa only [card_univ,Fintype.card_fin] using card_le_univ (cut a b))⟩)

private theorem cut_same {a b c d : ℝ} (h : stamp a b = stamp c d) : cut a b = cut c d := by
  have hb : 0 ≤ b ↔ 0 ≤ d := by
    simpa only [stamp,decide_eq_decide] using congrArg Prod.fst h
  have hc : (cut a b).card = (cut c d).card := by
    simpa only [stamp] using congrArg (fun x : Stamp => x.2.val) h
  rcases em (cut a b ⊆ cut c d) with hsub|hsub
  · exact eq_of_subset_of_card_le hsub hc.ge
  obtain ⟨i,hi,hj⟩ := not_subset.mp hsub
  symm
  apply eq_of_subset_of_card_le _ hc.le
  intro k hk
  simp only [cut,mem_filter,mem_univ,true_and,not_lt] at hi hj hk ⊢
  have ht : d * (i.val : ℝ) < d * k.val := by linarith
  by_cases h : 0 ≤ b
  · have he := lt_of_mul_lt_mul_left ht (hb.mp h)
    linarith [mul_le_mul_of_nonneg_left he.le h]
  · have he : (k.val:ℝ) < i.val := by
      by_contra! h'
      exact ht.not_ge (mul_le_mul_of_nonpos_left h' (le_of_not_ge (mt hb.mpr h)))
    linarith [mul_le_mul_of_nonpos_left he.le (le_of_not_ge h)]

def rowIndex (U : Hidden) (i : Site) : Fin (L+1) :=
  if U.2.2 = 0 then ⟨c i, Nat.lt_succ_of_le (encoded i).2.2.1⟩
  else ⟨p i,Nat.lt_succ_of_le (encoded i).1⟩

theorem ties_linear (U V : Hidden) (hu : U ≠ 0) :
    ∃ a b : ℝ, ∀ i : Site, g U i = 0 → g V i = a + b*(rowIndex U i).val := by
  by_cases hc : U.2.2 = 0
  · by_cases hp : U.2.1 = 0
    · refine ⟨0,0,?_⟩
      intro i hi
      exfalso
      apply hu
      have h0 : U.1 = 0 := by simpa [g,gate,hc,hp] using hi
      exact Prod.ext h0 (Prod.ext hp hc)
    refine ⟨V.1-V.2.1*U.1/U.2.1,V.2.2,?_⟩
    intro i hi
    simp only [g,gate,x,hc,zero_mul,add_zero] at hi
    simp only [rowIndex,if_pos hc,g,gate,x]
    field_simp
    linear_combination V.2.1 * hi
  · refine ⟨V.1-V.2.2*U.1/U.2.2,V.2.1-V.2.2*U.2.1/U.2.2,?_⟩
    intro i hi
    simp only [g,gate,x] at hi
    simp only [rowIndex,if_neg hc,g,gate,x]
    field_simp
    linear_combination V.2.2 * hi

def ShortMasks (B : Set State) := ∃ code : State → Stamp,
    ∀ X ∈ B, ∀ Y ∈ B, code X = code Y → live L (u X) = live L (u Y)

theorem compress {U : Hidden} (hu : U ≠ 0) (B : Set State) (hb : ∀ X ∈ B, Near U (u X)) :
    ShortMasks B := by
  choose r s h using (fun X => ties_linear U (u X) hu)
  refine ⟨fun X => stamp (r X) (s X),?_⟩
  intro X hx Y hy he
  ext i
  rw [mem_live,mem_live]
  by_cases ht : g U i = 0
  · rw [h X i ht,h Y i ht]
    have hh := (show rowIndex U i ∈ cut (r X) (s X) ↔ rowIndex U i ∈ cut (r Y) (s Y) by
      rw [cut_same he])
    simpa only [cut,mem_filter,mem_univ,true_and] using hh
  · have h0 := (hb X hx i).2.trans (hb Y hy i).2.symm
    by_cases hh : 0 < g (u X) i
    · rw [if_pos hh] at h0
      exact iff_of_true hh (by by_contra h';rw [if_neg h'] at h0;exact ht h0)
    · rw [if_neg hh] at h0
      exact iff_of_false hh (fun h' => by rw [if_pos h'] at h0;exact ht h0.symm)

end MAIS.CoinLine.Parity
