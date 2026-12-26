module

public import RankCompetition.NR01.TransferSpanCuts
public import RankCompetition.NR01.TransferMaximal

/-! A sufficient condition on the smaller of the two factor spans.
Every pair of positions has to be distinguished by two coordinates
whose nonzero supports are disjoint. The condition only concerns
supports in the original factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] (F : V → I → ℝ)

def distinguishes := ∀ x y, x ≠ y → ∃ i j, F x i ≠ 0 ∧ F y j ≠ 0 ∧ separate F univ i j

def mark (x : V) := univ.filter fun i => F x i ≠ 0

def graph : Conflicts I where
  near i := univ.filter fun j => i = j ∨
    live F univ i ∧ live F univ j ∧ separate F univ i j
  refl i := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  symm := by
    intro i j h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp h).2 with he|⟨hj,hi,hs⟩
    · exact Or.inl he.symm
    exact Or.inr ⟨hi,hj,hs.swap⟩

variable {F}

omit [DecidableEq I] [Fintype I] in
lemma distinguishes.split (h : distinguishes F) : splittable F univ := by
  intro W _ hW
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hW
  obtain ⟨i,j,hi,hj,he⟩ := h x y hne
  exact ⟨i,j,⟨x,hx,hi⟩,⟨y,hy,hj⟩,fun z _ => he z (mem_univ _)⟩

lemma distinguishes.apart (h : distinguishes F) : (graph F).CrossedSupports (mark F) := by
  intro x y hxy
  obtain ⟨i,j,hi,hj,he⟩ := h x y hxy
  have hne : i ≠ j := by
    rintro rfl
    exact hi ((he _ (mem_univ x)).resolve_left hi)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,hne,
    mem_filter.mpr ⟨mem_univ _,Or.inr ⟨⟨x,mem_univ _,hi⟩,⟨y,mem_univ _,hj⟩,he⟩⟩⟩

lemma graph_free (h : ¬triple F univ) : (graph F).TriangleFree := by
  intro i j k hij hik hjk hi hj hk
  obtain ⟨hi',hj',hij'⟩ := (mem_filter.mp hi).2.resolve_left hij
  obtain ⟨_,hk',hik'⟩ := (mem_filter.mp hj).2.resolve_left hik
  have hjk' := ((mem_filter.mp hk).2.resolve_left hjk).2.2
  exact h ⟨i,j,k,hi',hj',hk',hij',hik',hjk'⟩

lemma graph_independent (F : V → I → ℝ) (x) : (graph F).Independent (mark F x) := by
  intro i hi j hj he
  exact (mem_filter.mp he).2.resolve_right (fun h =>
    (h.2.2 x (mem_univ _)).elim (mem_filter.mp hi).2 (mem_filter.mp hj).2)

lemma rank_arithmetic {d m r : ℕ} (hs : 2 * d ≤ r + 3)
    (hb : 2 * m ≤ 2^d) (ht : 8 * m ≤ 3 * 2^d) :
    8 * m^2 ≤ (8 + r%2) * 2^r := by
  rcases Nat.mod_two_eq_zero_or_one r with he|he
  · have h := Nat.pow_le_pow_left hb 2
    rw [mul_pow,← pow_mul,mul_comm d 2] at h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*d ≤ r+2 by omega)
    rw [pow_add] at hp
    rw [he]
    omega
  have h := Nat.pow_le_pow_left ht 2
  rw [mul_pow,mul_pow,← pow_mul,mul_comm d 2] at h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  rw [pow_add] at hp
  rw [he]
  omega

theorem distinguishes.bound (h : distinguishes F) (hn : ∀ x, F x ≠ 0)
    (hs : 2 * dim F univ ≤ Fintype.card I + 3) :
    8 * Fintype.card V ^ 2 ≤ (8 + Fintype.card I % 2) * 2^(Fintype.card I) := by
  by_cases ht : triple F univ
  · have hb := binary h.split (fun x _ => hn x)
    have hc := ternary h.split (fun x _ => hn x) ht
    rw [card_univ] at hb hc
    exact rank_arithmetic hs hb hc
  exact Nat.mul_le_mul (Nat.le_add_right _ _) ((graph_free ht).bound (graph_independent F) h.apart)

end RankCompetition.NR01.Transfer.SpanCuts
