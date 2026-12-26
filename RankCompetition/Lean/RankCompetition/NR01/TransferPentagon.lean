module

public import RankCompetition.NR01.TransferNeighbor
public import RankCompetition.NR01.TransferLocal

/-! A simple lifted vertex with all neighboring projections on
the unit circle forces a large two-face below the proposed threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x : LiftVertices p}

def faceVertices (p : Pair n r) (x : LiftVertices p) (i j : Fin r) :=
  univ.filter fun y : LiftVertices p => ∀ k, x.val k = 0 → k ≠ i → k ≠ j → y.val k = 0

def LongFace (p : Pair n r) (x : LiftVertices p) :=
  ∃ i j, i ≠ j ∧ x.val i = 0 ∧ x.val j = 0 ∧ 5 ≤ (faceVertices p x i j).card

namespace LocalRays

variable (R : LocalRays p x)

lemma extension (hs : SimpleLift p) (hn : 3 ≤ n)
    {i j} (hi : x.val i = 0) (hj : x.val j = 0) (he : R.drop i ≠ R.drop j) :
    ∃ y ∈ faceVertices p x i j, y.val i ≠ 0 ∧ y.val j ≠ 0 ∧ y.val (R.drop i) = 0 := by
  have hne : i ≠ j := fun e => he (congrArg _ e)
  obtain ⟨S⟩ := hs.rays hn (R.next i)
  let y := S.next j
  have hd : R.drop i ≠ j := by
    intro e
    have h := R.starts i
    rw [e,hj] at h
    exact lt_irrefl 0 h
  have hd' : y.val (R.drop i) = 0 := S.keeps j _ (R.ends i hi) hd
  have hk (k) (hk : x.val k = 0) (h₁ : k ≠ i) (h₂ : k ≠ j) : y.val k = 0 :=
    S.keeps j _ (R.keeps i k hk h₁) h₂
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,hk⟩,?_,(S.rise j).ne',hd'⟩
  intro h
  have hu : y = R.next j := by
    apply R.moved hj (S.rise j).ne'
    intro k hk' hkj
    by_cases hki : k = i
    · exact hki.symm ▸ h
    exact hk _ hk' hki hkj
  rw [hu] at hd'
  exact he (R.sole_drop hs hj (R.starts i).ne' hd')

lemma big (hs : SimpleLift p) (hn : 3 ≤ n)
    {i j} (hi : x.val i = 0) (hj : x.val j = 0)
    (he : R.drop i ≠ R.drop j) (hf : ¬R.Fourth i j) :
    5 ≤ (faceVertices p x i j).card := by
  obtain ⟨y,hy,hi',hj',hd⟩ := R.extension hs hn hi hj he
  obtain ⟨z,hz,hj'',hi'',hd'⟩ := R.extension hs hn hj hi he.symm
  have hz' : z ∈ faceVertices p x i j :=
    mem_filter.mpr ⟨mem_univ _,fun k h h₁ h₂ => (mem_filter.mp hz).2 k h h₂ h₁⟩
  have hne : i ≠ j := fun e => he (congrArg _ e)
  have hxy : x ≠ y := by rintro rfl;contradiction
  have hxz : x ≠ z := by rintro rfl;contradiction
  have h₁ : (R.next i).val j = 0 := R.keeps _ _ hj hne.symm
  have h₂ : (R.next j).val i = 0 := R.keeps _ _ hi hne
  have h₃ : R.next i ≠ y := by rintro e;rw [e] at h₁;contradiction
  have h₄ : R.next i ≠ z := by rintro e;rw [e] at h₁;contradiction
  have h₅ : R.next j ≠ y := by rintro e;rw [e] at h₂;contradiction
  have h₆ : R.next j ≠ z := by rintro e;rw [e] at h₂;contradiction
  have h₇ : R.next i ≠ R.next j := by rintro e;rw [← e] at h₂;exact (R.rise i).ne' h₂
  have hyz : y ≠ z := by
    rintro rfl
    exact hf ⟨y,hi',hj',hd,hd',(mem_filter.mp hy).2⟩
  have hsub : ({x,R.next i,R.next j,y,z} : Finset (LiftVertices p)) ⊆
      faceVertices p x i j := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,fun _ h _ _ => h⟩) ?_
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,fun _ h h₁ _ => R.keeps _ _ h h₁⟩) ?_
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,fun _ h _ h₂ => R.keeps _ _ h h₂⟩)
      (insert_subset hy (singleton_subset_iff.mpr hz'))
  have hc := card_le_card hsub
  have hi₀ := (R.linked hi).ne
  have hj₀ := (R.linked hj).ne
  simpa [hi₀,hj₀,hxy,hxz,h₃,h₄,h₅,h₆,h₇,hyz] using hc

end LocalRays

theorem SimpleLift.long (hs : SimpleLift p) (hn : 3 ≤ n) (hr : r < prediction n)
    (hu : UnitStar p x) : LongFace p x := by
  obtain ⟨R⟩ := hs.rays hn x
  have he (i) : deficit p (R.next i) = 0 := by
    apply hu
    apply le_trans (card_le_card (show act p x \ act p (R.next i) ⊆ {i} from ?_)) (by simp)
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    exact mem_singleton.mpr (by_contra fun h =>
      hk' (mem_active.mpr (R.keeps i k (mem_active.mp hk) h)))
  by_contra h
  apply hr.not_ge
  apply R.lower_fourth hn hu.center he
  intro i j hi hj hne
  by_contra hf
  exact h ⟨i,j,fun e => hne (congrArg _ e),hi,hj,R.big hs hn hi hj hne hf⟩

end RankCompetition.NR01.Transfer
