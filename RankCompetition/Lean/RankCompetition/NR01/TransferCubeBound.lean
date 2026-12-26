module

public import RankCompetition.NR01.TransferCubeCode

/-! Above the threshold there are enough labels for both
orientations of every bit. Below the threshold, the rank estimate
already has the required parity correction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {F : V → I → ℝ} {W : Finset V} {a b : K → I} {S : Finset K}

lemma Pack.twice (p : Pack F W a b S) (h : Directed F W a b) (hc : Covers F W a b S)
    (hd : Large F W) : 2 * S.card ≤ Fintype.card K := by
  choose! g hg using (fun k hk => p.reverse h hc hd (k := k) hk)
  have hi : Set.InjOn g S := by
    intro x hx y hy he
    by_contra hn
    have he' := (hg x hx).1
    rw [he,(hg y hy).1] at he'
    exact p.diff _ hy _ hx (Ne.symm hn) _ (by simp [sides]) _ (by simp [sides]) he'
  have hs : Disjoint S (S.image g) := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    have ht := (hg y hy).1
    by_cases he : g y = y
    · rw [he] at ht
      exact (p.edge y hy).distinct ht
    exact p.diff _ hx _ hy he _ (by simp [sides]) _ (by simp [sides]) ht
  have hu := card_le_univ (S ∪ S.image g)
  rw [card_union_of_disjoint hs,card_image_of_injOn hi,← two_mul] at hu
  exact hu

theorem Large.squared (hd : Large F W) (h : Directed F W a b) :
    W.card ^ 2 ≤ 2 ^ Fintype.card K := by
  obtain ⟨S,p,hc⟩ := hd.maximal a b
  have hc' := p.code (Subset.refl _) (h.marks hc)
  have hp := Nat.pow_le_pow_left hc' 2
  rw [← pow_mul,mul_comm S.card] at hp
  exact hp.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (p.twice h hc hd))

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
lemma Directed.split (h : Directed F W a b) : splittable F W := by
  intro U hu hc
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨k,e,h₁,h₂⟩ := h x (hu hx) y (hu hy) hxy
  exact ⟨a k,b k,⟨x,hx,(mem_hit.mp h₁).2⟩,⟨y,hy,(mem_hit.mp h₂).2⟩,
    fun _ hz => e.apart _ (hu hz)⟩

theorem Directed.bound (h : Directed F W a b) (hn : ∀ x ∈ W, F x ≠ 0)
    (hp : ∀ x ∈ W, ∀ i, 0 ≤ F x i) (hs : 2 * dim F W ≤ Fintype.card K + 3) :
    8 * W.card ^ 2 ≤ (8 + Fintype.card K % 2) * 2 ^ Fintype.card K := by
  by_cases he : 8 * W.card ≤ 3 * 2 ^ dim F W
  · exact rank_arithmetic hs (binary h.split hn) he
  have hd : Large F W := ⟨hp,hn,h.split,lt_of_not_ge he⟩
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (hd.squared h)

end RankCompetition.NR01.Transfer.SpanCuts.Cube
