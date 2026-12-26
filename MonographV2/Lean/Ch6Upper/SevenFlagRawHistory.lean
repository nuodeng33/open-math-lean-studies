import Ch6Upper.SevenFlagEveryPath

/-! Ordered degree triples for unnormalized real gates. Unproductive
steps do not change the register and are discarded. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds AlgebraicBoundary
noncomputable section

/-- A new pivot is a leading degree in the enlarged register which no
nonzero polynomial in the old register attains. -/
def NewPivot (V W : Space ℝ) (z : ℕ) : Prop :=
  (∃ w ∈ W, w ≠ 0 ∧ w.natDegree = z) ∧
  ∀ v ∈ V, v ≠ 0 → v.natDegree ≠ z

inductive RawHistory : Space ℝ → List Edge → Prop where
  | start : RawHistory (inputs ℝ) []
  | gate {V : Space ℝ} {es : List Edge} {f g : ℝ[X]} {z : ℕ}
      (old : RawHistory V es) (hf : f ∈ V) (hg : g ∈ V) (fresh : f*g ∉ V)
      (hz : NewPivot V (adjoin V (f*g)) z) :
      RawHistory (adjoin V (f*g))
        (es ++ [(max f.natDegree g.natDegree, min f.natDegree g.natDegree, z)])

variable {V : Space ℝ} {s : State} {f g p : ℝ[X]} {z : ℕ}

theorem ActualTrail.ordered_gate (tr : ActualTrail V s)
    (hf : f ∈ V) (hg : g ∈ V) (fresh : f*g ∉ V) (order : g.natDegree ≤ f.natDegree)
    (hz : NewPivot V (adjoin V (f*g)) z) :
    ∃ t, ActualTrail (adjoin V (f*g)) t ∧ t.path = s.path ++ [(f.natDegree,g.natDegree,z)] := by
  have hzold : z ∉ s.old := by
    intro h
    obtain ⟨w, hw, hn, hd⟩ := (tr.pivots z).mp h
    exact hz.2 w hw hn hd
  obtain ⟨a,b,ha,hb,ea,eb,out,eq⟩ := normalize_pair tr.inputs_mem.1 hf hg fresh
  obtain ⟨v,u,hv,hn,hle,hmon,hu,hdeg,hrows,hspan,hpiv⟩ :=
    monic_remainder_ch6 tr.pivots out tr.fixed.1
  let data : NormalizedStep V s.old a b v u :=
    ⟨ha,hb,by omega,out,hv,hn,hle,hmon,hu,hdeg,hrows,hspan,hpiv⟩
  rw [eq] at hz ⊢
  have vz := (Finset.mem_insert.mp ((hpiv z).mpr hz.1)).resolve_right hzold
  refine ⟨_, tr.step data, ?_⟩
  simp only [addEdge, ea, eb, vz]

theorem RawHistory.normalized {es : List Edge} (h : RawHistory V es) :
    ∃ t, ActualTrail V t ∧ t.path = es := by
  induction h with
  | start => exact ⟨_, ActualTrail.start, rfl⟩
  | @gate W xs a b d _ ha hb fresh pivot ih =>
    obtain ⟨t, tr, rfl⟩ := ih
    rcases le_total b.natDegree a.natDegree with hle | hle
    · rw [max_eq_left hle, min_eq_right hle]
      exact tr.ordered_gate ha hb fresh hle pivot
    · rw [mul_comm a b] at fresh pivot ⊢
      rw [max_eq_right hle, min_eq_left hle]
      exact tr.ordered_gate hb ha fresh hle pivot

theorem RawHistory.extend {es : List Edge} (h : RawHistory V es)
    (hf : f ∈ V) (hg : g ∈ V) (fresh : f*g ∉ V) :
    ∃ xs, RawHistory (adjoin V (f*g)) xs ∧ xs.length = es.length + 1 := by
  obtain ⟨s, tr, _⟩ := h.normalized
  obtain ⟨v, _, hn, _, hpiv⟩ := tr.pivots.reduce fresh
  have newP : NewPivot V (adjoin V (f*g)) (f*g-v).natDegree := by
    refine ⟨(hpiv _).mp (Finset.mem_insert_self _ _), ?_⟩
    intro p hmem hne he
    exact hn (he ▸ tr.pivots.mem hmem hne)
  exact ⟨_, h.gate hf hg fresh newP, by simp⟩

theorem RawHistory.readout {es : List Edge} {n : ℕ} (h : RawHistory V es)
    (run : Computes V n p) :
    ∃ W xs, RawHistory W xs ∧ xs.length ≤ es.length + n ∧ p ∈ W := by
  induction run generalizing es with
  | finish hp => exact ⟨_,_,h,le_rfl,hp⟩
  | @gate W n p a b ha hb _ ih =>
    by_cases old : a*b ∈ W
    · have he : W ⊔ Submodule.span ℝ {a*b} = W := le_antisymm
        (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr old)) le_sup_left
      rw [he] at ih
      obtain ⟨U,xs,hu,hlen,hit⟩ := ih h
      exact ⟨_,_,hu,by omega,hit⟩
    obtain ⟨ys, hy, hle⟩ := h.extend ha hb old
    obtain ⟨U,xs,hu,hlen,hit⟩ := ih hy
    exact ⟨_,_,hu,by omega,hit⟩

#print axioms RawHistory.normalized
#print axioms RawHistory.readout
end
end MF25.SevenFlag
