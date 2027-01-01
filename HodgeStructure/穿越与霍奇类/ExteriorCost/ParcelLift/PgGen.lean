import PgTriple

namespace Crown
open Equiv Equiv.Perm

variable {A : Type} [DecidableEq A]
  {a b i c : A} {K : Subgroup (Perm A)}

theorem tri_reverse (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) :
    tri a b c = swap a c * swap a b := by
  apply Equiv.ext
  intro x
  simp only [tri, mul_apply, swap_apply_def]
  grind

theorem tri_turn (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) :
    tri a b c = tri b c a := by
  rw [tri_reverse r p.symm q.symm,swap_comm b a]
  rfl

theorem tri_inv (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) :
    (tri a b c)⁻¹ = tri a c b := by
  rw [tri_reverse p q r,tri_reverse q p r.symm,mul_inv_rev,swap_inv,swap_inv]

theorem tri_join (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c)
    (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) :
    tri i a c * tri i b a = tri i b c := by
  rw [tri_reverse ia ic q,tri_reverse ib ia p.symm,tri_reverse ib ic r]
  simp [mul_assoc]

theorem tri_pair (ia : i ≠ a) (ib : i ≠ b) (p : a ≠ b) :
    tri i a b * tri i b c = tri a b c := by
  apply Equiv.ext
  intro x
  simp only [tri,mul_apply,swap_apply_def]
  grind

theorem tri_any
    (h : ∀ a b, i ≠ a → i ≠ b → a ≠ b → tri i a b ∈ K)
    (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) : tri a b c ∈ K := by
  by_cases ha : i = a
  · subst i
    exact h b c p q r
  by_cases hb : i = b
  · subst i
    rw [tri_turn p q r]
    exact h c a r p.symm q.symm
  by_cases hc : i = c
  · subst i
    rw [tri_turn p q r,tri_turn r p.symm q.symm]
    exact h a b ha hb p
  rw [← tri_pair ha hb p]
  exact K.mul_mem (h _ _ ha hb p) (h _ _ hb hc r)

theorem tri_span [Fintype A]
    (h : ∀ a b, i ≠ a → i ≠ b → a ≠ b → tri i a b ∈ K) :
    alternatingGroup A ≤ K := by
  rw [← closure_three_cycles_eq_alternating,Subgroup.closure_le]
  intro g hg
  change g.IsThreeCycle at hg
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.supportFinset.card by
    rw [hg.card_supportFinset]; decide)
  have hn := hg.nodup_iff_mem_supportFinset.mpr ha
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  rw [hg.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha]
  exact tri_any h hn.1.1 hn.1.2 hn.2.1

end Crown
