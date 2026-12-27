module

public import RankCompetition.NR01.GaleSweepGeometryCode
public import RankCompetition.NR01.GaleForbid
public import RankCompetition.NR01.TransferNineSigned

/-! A first event removes every negative term in the weight
of an oriented witness against the opposite seat. A last
event removes every positive term. Four alternating events
therefore contradict the geometric separation theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Sweep

open RankCompetition.NR01.Odd RankCompetition.NR01.Gale.Flag

namespace Geometry.Chart

open RankCompetition.NR01.Odd.Slice

variable {n L : ℕ} [NeZero L] {q : Pair n 9} {P : Picture q} {p : Fin 276}
  (D : Chart P p) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L)
  {A B : ℕ} {z : E}

lemma oriented (h : (A,B) ∈ Nine.cuts p.val ∨ (B,A) ∈ Nine.cuts p.val) :
    ∃ z ∈ P.lhs, z ≠ 0 ∧ (support z).card ≤ 6 ∧
      (∀ j, z j < 0 → A.testBit (D.π j).val = true) ∧
      (∀ j, 0 < z j → B.testBit (D.π j).val = true) := by
  rcases h with h | h
  · obtain ⟨z,hz,hne,hc,ha,hb⟩ := Nine.signed_cuts P.gen P.anchor D.represents h
    have hs : support (-z) = support z := by ext i; simp
    exact ⟨-z,P.lhs.neg_mem hz,neg_ne_zero.mpr hne,by rw [hs,hc];decide,
      fun j hj => ha j (neg_lt_zero.mp hj),fun j hj => hb j (neg_pos.mp hj)⟩
  obtain ⟨z,hz,hne,hc,hb,ha⟩ := Nine.signed_cuts P.gen P.anchor D.represents h
  exact ⟨z,hz,hne,by rw [hc];decide,ha,hb⟩

lemma edge_zero {i : Fin L} {j : Fin 9} (ha : A &&& D.edge C i = A)
    (hj : A.testBit (D.π j).val = true) : (C.Y i).val j = 0 := by
  have h := contains_bit ha hj
  rw [edge,Nat.testBit_or,Bool.or_eq_true,Nine.support_bit,Nine.support_bit] at h
  by_contra hy
  have hn : j ∈ support (C.Y i).val := mem_support.mpr hy
  rcases h with h|h
  · exact disjoint_left.mp ((C.touch i i).mpr (.inl rfl)) (mem_support.mpr h) hn
  exact disjoint_left.mp ((C.touch (i+1) i).mpr (.inr rfl)) (mem_support.mpr h) hn

lemma first_weight {i : Fin L} (ha : A &&& D.edge C i = A)
    (hz : ∀ j, z j < 0 → A.testBit (D.π j).val = true) :
    0 ≤ weight z (C.Y i).val := by
  rw [weight_apply]
  refine sum_nonneg fun j _ => ?_
  rcases lt_or_ge (z j) 0 with hj|hj
  · simp [D.edge_zero C ha (hz j hj)]
  exact mul_nonneg hj ((C.Y i).property.1.2 j)

lemma last_weight {i : Fin L} (hb : B &&& D.edge C i = B)
    (hz : ∀ j, 0 < z j → B.testBit (D.π j).val = true) :
    weight z (C.Y i).val ≤ 0 := by
  rw [weight_apply]
  refine sum_nonpos fun j _ => ?_
  rcases lt_or_ge 0 (z j) with hj|hj
  · simp [D.edge_zero C hb (hz j hj)]
  exact mul_nonpos_of_nonpos_of_nonneg hj ((C.Y i).property.1.2 j)

theorem no_four {i j k l : Fin L} (hij : i < j) (hjk : j < k) (hkl : k < l) (r : ℕ)
    (h₁ : (Nine.firstBits p.val (D.edge C i)).testBit r)
    (h₂ : (Nine.lastBits p.val (D.edge C j)).testBit r)
    (h₃ : (Nine.firstBits p.val (D.edge C k)).testBit r)
    (h₄ : (Nine.lastBits p.val (D.edge C l)).testBit r) : False := by
  obtain ⟨A,B,hs,h⟩ := Nine.event_bits p r
  have e₁ := ((h _ (D.edge_lt C i)).1).mp h₁
  have e₂ := ((h _ (D.edge_lt C j)).2).mp h₂
  have e₃ := ((h _ (D.edge_lt C k)).1).mp h₃
  have e₄ := ((h _ (D.edge_lt C l)).2).mp h₄
  have hc : (A,B) ∈ Nine.cuts p.val ∨ (B,A) ∈ Nine.cuts p.val := by
    rcases hs with hs|hs|⟨rfl,rfl⟩
    · exact .inl hs
    · exact .inr hs
    exact False.elim (Nine.CutOps.outside (D.edge_lt C i) e₁)
  obtain ⟨z,hz,hne,ht,ha,hb⟩ := D.oriented hc
  refine C.forbids P.anchor P.other P.rank P.rank' P.perp P.gen' hz hne ht
    hij hjk hkl 0 ?_ ?_ ?_ ?_ <;> rw [zero_add]
  · exact D.first_weight C e₁ ha
  · exact D.last_weight C e₂ hb
  · exact D.first_weight C e₃ ha
  exact D.last_weight C e₄ hb

end Geometry.Chart

end RankCompetition.NR01.Gale.Sweep
