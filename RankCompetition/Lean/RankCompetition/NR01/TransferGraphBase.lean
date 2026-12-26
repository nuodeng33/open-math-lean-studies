module

public import RankCompetition.NR01.TransferGraph
public import RankCompetition.NR01.TransferGraphCost
public import RankCompetition.NR01.TransferColor

/-! When only disjoint triples are left, erase the chosen label of
each triple and use the two orderings. This also handles the empty graph. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}
  {W : Finset V} {s : Finset I} {g : Conflicts I}

lemma State.restricted (h : g.State A W s) :
    let C := codes (fun x : W => A x.val) s
    (restriction C s).card = C.card := by
  dsimp only [restriction]
  apply card_image_of_injOn
  intro a ha b hb he
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp ha
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp hb
  obtain ⟨hl,hr⟩ := mem_erasures.mp hx
  obtain ⟨hl',hr'⟩ := mem_erasures.mp hy
  change a ∩ s = b ∩ s at he
  ext i
  by_cases hi : i ∈ s
  · simpa [hi] using (show i ∈ a ∩ s ↔ i ∈ b ∩ s by rw [he])
  have hf := h.fixed _ x.property _ y.property _ hi
  exact ⟨fun e => hl' (mem_sdiff.mpr ⟨hf.mp (hr e), hi⟩),
    fun e => hl (mem_sdiff.mpr ⟨hf.mpr (hr' e), hi⟩)⟩

lemma State.base_codes (h : g.State A W s) (hs : ∀ i ∈ s, g.settled s i) :
    let S := s.image (g.neighbors s)
    (codes (fun x : W => A x.val) s).card ≤ 4^S.card := by
  let S := s.image (g.neighbors s)
  let C := codes (fun x : W => A x.val) s
  have hi := restrict_family C S
  obtain ⟨he,_,hk⟩ := settled_partition hs
  change S.biUnion id = s at he
  rw [he, h.restricted] at hi
  refine hi.trans ?_
  have hm (B) (hB : B ∈ S) : (restriction C B).card ≤ 4 :=
    (erase_partial (h.settled_choice hs B hB)).trans (by rw [hk _ hB])
  simpa using (Finset.prod_le_prod hm)

lemma State.base (h : g.State A W s) (hr : Reversible A)
    (hs : ∀ i ∈ s, g.settled s i) : 3*W.card ≤ budget s.card := by
  let S := s.image (g.neighbors s)
  obtain ⟨hu,hDis,h₃⟩ := settled_partition hs
  have hm : s.card = 3*S.card := by
    have hsum := card_biUnion hDis
    rw [hu] at hsum
    rw [hsum]
    simp only [id_eq]
    rw [sum_congr rfl h₃, sum_const,smul_eq_mul, mul_comm]
  have hdim (x : W) : (A x.val ∩ s).card = S.card := by
    have hsum := partition_sum_aux S hDis (A x.val)
    rw [hu,sum_congr rfl (fun B hB => h.settled_choice hs B hB x)] at hsum
    simpa using hsum
  have he := hr.restrict W
  have hb := Nat.pow_le_pow_left (h.base_codes hs) 2
  have hpow : (4^S.card)^2 = 2^s.card * 2^S.card := by
    rw [hm,← pow_add,show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul]
    congr 1
    omega
  rw [hpow] at hb
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [budget_sq,mul_pow]
  split
  next hp =>
    have hw := (he.uniform s hdim).trans hb
    rw [Fintype.card_coe] at hw
    exact Nat.mul_le_mul_left 9 (Nat.le_of_mul_le_mul_right hw (by positivity))
  next hp =>
    have hw := (he.odd_count s hdim (by omega)).trans (Nat.mul_le_mul_left 8 hb)
    rw [Fintype.card_coe,← mul_assoc 8] at hw
    exact Nat.le_of_mul_le_mul_right hw (by positivity)

end RankCompetition.NR01.Transfer.Conflicts
