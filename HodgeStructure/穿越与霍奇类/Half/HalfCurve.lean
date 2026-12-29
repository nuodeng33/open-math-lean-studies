import HalfFour

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {S : J → Set (V ι)}

def Pair (S : J → Set (V ι)) :=
  ∃ (i j k l : ι) (a b : J), Apart i j k l ∧
    (∀ z, A i j k l z = 0 → z ∈ S a) ∧
    (∀ z, B i j k l z = 0 → z ∈ S b)

def Triple (S : J → Set (V ι)) :=
  ∃ (i j k l : ι) (a b c : J),
    (∀ z, z i = z j → z ∈ S a) ∧ (∀ z, z k = z l → z ∈ S b) ∧
    (∀ z, z i + z j = z k + z l → z ∈ S c)

theorem sixth (h : Pair S) : W S (cube ι) 2 ≤ 1/6 := by
  classical
  obtain ⟨i,j,k,l,a,b,e,ha,hb⟩ := h
  refine cover (insert_nonempty a {b}) (card_insert_le _ _ |>.trans (by simp)) ?_
  intro s
  rcases four i j k l s with d|d
  · exact ⟨a,by simp,_,ha _ (correctionA e _),shift i j _ _ d⟩
  · exact ⟨b,by simp,_,hb _ (correctionB e _),shift i k _ _ d⟩

omit [Fintype ι] in
theorem sum_of_diff (s : Finset ι) {i j : ι} (h : bits s i ≠ bits s j) :
    bits s i + bits s j = 1 := by
  rcases zeroOrOne s i with a|a <;> rcases zeroOrOne s j with b|b <;>
    simp [a,b] at h ⊢

theorem three (h : Triple S) : W S (cube ι) 3 ≤ 0 := by
  classical
  obtain ⟨i,j,k,l,a,b,c,ha,hb,hc⟩ := h
  refine cover (insert_nonempty a {b,c}) ?_ ?_
  · have hcard : (insert b {c} : Finset J).card ≤ 2 :=
      (card_insert_le b _).trans (by simp)
    exact (card_insert_le a _).trans (Nat.succ_le_succ hcard)
  intro s
  by_cases ha' : bits s i = bits s j
  · exact ⟨a,by simp,_,ha _ ha',(dist_self _).le⟩
  by_cases hb' : bits s k = bits s l
  · exact ⟨b,by simp,_,hb _ hb',(dist_self _).le⟩
  exact ⟨c,by simp,_,hc _ ((sum_of_diff s ha').trans (sum_of_diff s hb').symm),
      (dist_self _).le⟩

theorem curve [Nonempty J] (he : ∀ a, (S a).Nonempty) (hn : ∀ a, ∃ x, Normal (S a) x)
    (ha : Pair S) (hb : Triple S) :
    W S (cube ι) 1 = 1/2 ∧ W S (cube ι) 2 = 1/6 ∧
    (∀ j ≥ 3, W S (cube ι) j = 0) ∧ W_inf S (cube ι) = 0 := by
  have lo (j : ℕ) (hj : 1 ≤ j) := W_inf_le_W S compact inhabited he hj
  have z := W_inf_nonneg S compact inhabited
  refine ⟨le_antisymm ?_ (one he hn),le_antisymm (sixth ha) (two he hn),?_,
    le_antisymm ((lo 3 (by decide)).trans (three hb)) z⟩
  · obtain ⟨i,j,k,l,a,_,_,ha',_⟩ := ha
    exact half (b := a) (ha' _ (by unfold A mid; ring))
  · intro j hj
    exact le_antisymm ((W_antitone S compact inhabited (by decide : 1 ≤ 3) hj).trans
      (three hb)) (z.trans (lo j (by omega)))

end HalfTest
