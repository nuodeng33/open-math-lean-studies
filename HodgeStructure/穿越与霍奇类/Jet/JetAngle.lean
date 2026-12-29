import JetResidue

namespace JetChoices

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def turn (i : ι) (s : Word ι) : Word ι := fun j => if j=i then !(s j) else s j
def changeTwo (i j : ι) (s : Word ι) := turn j (turn i s)

theorem corners {s : Word ι} {w : Word ι → ℤ}
    (large : ∀ t, t ≠ s → t ≠ flip s → w t = 0)
    (hc : Fintype.card ι = 21) (i j : ι) (hne : i ≠ j) :
    w (turn i s)=0 ∧ w (turn j s)=0 ∧ w (changeTwo i j s)=0 := by
  have sz : ({i,j} : Finset ι).card < (univ : Finset ι).card := by
    rw [card_univ,hc,card_pair hne]
    decide
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card sz
  simp at hk
  have m (l : ι) : (!(s l)) ≠ s l := by cases s l <;> decide
  have u (l : ι) (ht : k ≠ l) : w (turn l s) = 0 := by
    apply large
    · intro e
      apply m l
      simpa [turn] using congrFun e l
    · intro e
      apply m k
      simpa [turn,flip,ht] using (congrFun e k).symm
  refine ⟨u _ hk.1,u _ hk.2,large _ ?_ ?_⟩
  · intro e
    apply m i
    simpa [changeTwo,turn,hne] using congrFun e i
  · intro e
    apply m k
    simpa [changeTwo,turn,flip,hk.1,hk.2] using (congrFun e k).symm

/-- One infinitesimal common rotation and the two-slot tests at
    cosine -10/11, with the other signs held fixed. -/
def AngleTest (w : Word ι → ℤ) (i : ι) :=
  ∀ s, ∃ c : ι → ℝ,
    2 * (∑ j ∈ univ.erase i, c j) = (w s:ℝ) - (w (turn i s):ℝ) ∧
    ∀ j, i ≠ j → 84 * c j ≤ (w s:ℝ) + 21*(w (turn i s):ℝ) +
      21*(w (turn j s):ℝ)+441*(w (changeTwo i j s):ℝ)+484

theorem cannot {w : Word ι → ℤ} (hc : Fintype.card ι = 21)
    (hw : ∀ s, 0 ≤ w s) (i : ι)
    (hm : ∀ j, i ≠ j → moment w i j % 2048 = 1024)
    (angle : AngleTest w i) : (∑ s, w s) ≠ 1024 := by
  intro tot
  obtain ⟨s,hs,hl⟩ := large hw tot i hm
  obtain ⟨c,row,bound⟩ := angle s
  have sc : (univ.erase i).card = 20 := by rw [card_erase_of_mem (mem_univ i),card_univ,hc]
  have hb (j) (hj : j ∈ univ.erase i) : 84*c j ≤ (w s:ℝ)+484 := by
    have ne := (mem_erase.mp hj).1.symm
    obtain ⟨hp,hq,hr⟩ := corners hl hc i j ne
    simpa [hp,hq,hr] using bound j ne
  have hh := sum_le_sum hb
  rw [← mul_sum,sum_const,nsmul_eq_mul,sc] at hh
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (univ.erase i).card by omega)
  have hz := (corners hl hc i j (mem_erase.mp hj).1.symm).1
  rw [hz] at row
  have h512 : (512:ℝ) ≤ (w s:ℝ) := by exact_mod_cast hs
  norm_num at row hh
  linarith

end JetChoices
