module

public import RankCompetition.NR01.TransferOrbit

/-! A coordinate difference supported on one label fixes the direction
of a chord. Two directions at a common vertex control their whole
nonnegative cone, so a mask rectangle must occur in circular order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)} {x y z w : Fin n} {a b : Fin r}

def Corner (A : Fin n → Finset (Fin r)) (x y z w : Fin n) : Prop :=
  ∃ a b, a ≠ b ∧ A x \ A y ⊆ {a} ∧ A x \ A z ⊆ {b} ∧ A x \ A w ⊆ {a,b}

def Quad (x y z w : Fin n) := Around x y w ∧ Around x w z

lemma Masks.restricted (hm : Masks u v A)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {T : Finset (Fin r)} (ht : A x \ A y ⊆ T) (i : Fin n) (hi : i = before x ∨ i = x) :
    slack n i y = ∑ k ∈ T, u i k * v k y := by
  rw [he]
  symm
  apply Finset.sum_subset (subset_univ _)
  intro k _ hk
  by_cases hx : k ∈ A x
  · have hy : k ∈ A y := by_contra fun hn => hk (ht (mem_sdiff.mpr ⟨hx,hn⟩))
    rw [(hm y k).2 hy,mul_zero]
  rcases hi with rfl|rfl
  · rw [((hm x k).1 hx).1,zero_mul]
  rw [((hm i k).1 hx).2,zero_mul]

lemma Masks.single (hm : Masks u v A)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (ht : A x \ A y ⊆ {a}) :
    slack n (before x) y = u (before x) a*v a y ∧ slack n x y = u x a*v a y := by
  rw [hm.restricted he ht _ (Or.inl rfl),hm.restricted he ht _ (Or.inr rfl)]
  simp

lemma Masks.no_fork (hm : Masks u v A) (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hx : x ≠ y) (hz : x ≠ z) (hy : A x \ A y ⊆ {a}) (hw : A x \ A z ⊆ {a}) :
    y = z := by
  have eq : turn x y z = 0 := by
    unfold turn
    rw [(hm.single he hy).1,(hm.single he hy).2,(hm.single he hw).1,(hm.single he hw).2]
    ring
  by_contra h
  rcases around_cases hx hz h with hu|hu
  · exact (hu.turn_pos hn).ne' eq
  rw [turn_skew,neg_eq_zero] at eq
  exact (hu.turn_pos hn).ne' eq

lemma Masks.inj (hm : Masks u v A) (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hx : A x ⊆ A y) : x = y := by
  obtain ⟨f,hf,h⟩ := separating_height hn
  obtain ⟨a,b,h₀⟩ := h x
  apply hf
  have ht : A x \ A y ⊆ ∅ := by rw [sdiff_eq_empty_iff_subset.mpr hx]
  have hg := h₀ y
  rw [hm.restricted he ht _ (Or.inl rfl),hm.restricted he ht _ (Or.inr rfl),
    sum_empty,sum_empty,mul_zero,mul_zero,add_zero] at hg
  exact (sub_eq_zero.mp hg).symm

lemma Masks.cone (hm : Masks u v A)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hab : a ≠ b) (hy : A x \ A y ⊆ {a}) (hz : A x \ A z ⊆ {b})
    (hw : A x \ A w ⊆ {a,b}) (ht : 0 < turn x y z) :
    0 ≤ turn x y w ∧ 0 ≤ turn x w z := by
  obtain ⟨l₁,r₁⟩ := hm.single he hy
  obtain ⟨l₂,r₂⟩ := hm.single he hz
  let d := u (before x) a*u x b-u x a*u (before x) b
  have hd : 0 < d := by
    have e : 0 < d*(v a y*v b z) := ht.trans_eq (by
      unfold turn d
      rw [l₁,l₂,r₁,r₂]
      ring)
    exact pos_of_mul_pos_left e (mul_nonneg (hv _ _) (hv _ _))
  unfold turn
  rw [l₁,r₁,l₂,r₂,hm.restricted he hw _ (Or.inl rfl),hm.restricted he hw _ (Or.inr rfl),
    sum_pair hab,sum_pair hab]
  constructor
  · convert mul_nonneg hd.le (mul_nonneg (hv a y) (hv b w)) using 1
    unfold d
    ring
  convert mul_nonneg hd.le (mul_nonneg (hv a w) (hv b z)) using 1
  unfold d
  ring

lemma Masks.rectangle (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hx : x ≠ y) (hz : x ≠ z) (hw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h : Corner A x y z w) : Quad x y z w ∨ Quad z w x y := by
  obtain ⟨a,b,hab,hy,hz',hw'⟩ := h
  rcases around_cases hx hz hyz with ht|ht
  · obtain ⟨h₁,h₂⟩ := hm.cone hv he hab hy hz' hw' (ht.turn_pos hn)
    exact Or.inl ⟨around_of_turn hn hx hw hyw h₁,around_of_turn hn hw hz hzw.symm h₂⟩
  rw [pair_comm] at hw'
  obtain ⟨h₁,h₂⟩ := hm.cone hv he hab.symm hz' hy hw' (ht.turn_pos hn)
  exact Or.inr ⟨(around_of_turn hn hz hw hzw h₁).compose
    (around_of_turn hn hw hx hyw.symm h₂),ht.rotate⟩

end RankCompetition.NR01.Transfer
