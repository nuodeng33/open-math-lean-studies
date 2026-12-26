module

public import RankCompetition.NR01.TransferWedgeSign

/-! Between a disappearance and a later return of a label,
one endpoint must involve at least three labels in a common
adjacent block. The order here is measured from a fixed row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open Feedback

variable {n r : ℕ} {i j z : Fin n}

def place (i j : Fin n) :=
  if i.val ≤ j.val then j.val-i.val else n+j.val-i.val

lemma place_pos : 0 < place i j ↔ i ≠ j := by
  unfold place
  split <;> omega

lemma place_lt (i j : Fin n) : place i j < n := by
  unfold place
  split <;> omega

lemma place_inj (i : Fin n) : Function.Injective (place i) := by
  intro x y he
  unfold place at he
  split at he <;> split at he <;> omega

lemma place_after (h : after j ≠ i) : place i (after j) = place i j + 1 := by
  have h' : (after j).val = if j.val + 1 < n then j.val + 1 else 0 := by
    unfold after
    split <;> simp_all
  unfold place
  split at h' <;> split <;> split <;> omega

lemma place_step (h : place i z < place i j) : after z ≠ i ∧
    place i (after z) = place i z + 1 := by
  have he : after z ≠ i := by
    intro he
    have ht := place_lt i j
    subst i
    have h' : (after z).val = if z.val+1 < n then z.val+1 else 0 := by
      unfold after
      split <;> simp_all
    unfold place at h
    split at h' <;> split at h <;> split at h <;> omega
  exact ⟨he,place_after he⟩

lemma place_around (h : 0 < place i z) (h' : place i z < place i j) : Around i z j := by
  unfold place at h h'
  unfold Around
  split at h <;> split at h' <;> split at h' <;> omega

def enters (f : Fin n → ℝ) (j : Fin n) := f j = 0 ∧ 0 < f (after j)
def leaves (f : Fin n → ℝ) (j : Fin n) := 0 < f j ∧ f (after j) = 0

variable {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {k : Fin r}

def costly (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ) (i : Fin n) (k : Fin r) :=
  univ.filter fun j => (enters (v k) j ∨ leaves (v k) j) ∧ 3 ≤ (slots u v i j).card

theorem gap (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) (hk : 0 < u i k)
    (hz : leaves (v k) z) (hj : enters (v k) j) (h : place i z < place i j) :
    z ∈ costly u v i k ∨ j ∈ costly u v i k := by
  by_cases h₁ : 3 ≤ (slots u v i z).card
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inr hz,h₁⟩)
  by_cases h₂ : 3 ≤ (slots u v i j).card
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,Or.inl hj,h₂⟩)
  have hk' : k ∈ rowMasks u i := mem_filter.mpr ⟨mem_univ _,Or.inr hk.ne'⟩
  have hz' (y : Fin n) (hy : 0 < v k y) : ¬incident i y :=
    fun e => (mul_pos hk hy).ne' (zero_atom hu hv he _ _ ((zero_iff hn _ _).mpr e) k)
  have hs := place_step h
  have hzi : ¬incident z i := by
    intro hi
    rcases incident_edge hi with hi|hi
    · exact hz' z hz.1 (Or.inl (congrArg Fin.val hi))
    exact hs.1 hi.symm
  have hji : ¬incident j i := by
    intro hi
    rcases incident_edge hi with hi|hi
    · rw [hi] at hk
      exact (mul_pos hk hj.2).ne' (zero_atom hu hv he _ _ (slack_right j) k)
    exact hz' (after j) hj.2 (Or.inl (congrArg Fin.val hi))
  have htest (x : Fin n) (hx : ¬incident x i) : 0 < turn i x (after x) := by
    rw [turn_after]
    exact mul_pos (slack_strict hn _) (off_positive hn hx)
  have hp := htest z hzi
  have hq := htest j hji
  rw [reduce_turn he hk' (.inl hz.1) (by omega),hz.2,zero_mul,sub_zero] at hp
  rw [reduce_turn he hk' (.inr hj.2) (by omega),hj.1,zero_mul,zero_sub,neg_pos] at hq
  have hd := test_order hn hu (pos_of_mul_pos_right hp hz.1.le)
    (neg_of_mul_neg_right hq hj.2.le)
  exact (hd.2 (place_around (by omega) ((show place i (after z) ≤ place i j by omega).lt_of_ne
    (fun e => hd.1 (place_inj i e))))).elim

end RankCompetition.NR01.Transfer.Wedge
