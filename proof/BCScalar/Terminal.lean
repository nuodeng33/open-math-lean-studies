module

public import BCScalar.Absorb

/-! PAIR-CHARTS. True scalar realizations are exactly the true joint readouts with a free old row. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

def terminal (s : Kind) (G D : ℝ[X]) (u : Auxiliary) :=
  G*D + writeAux (s.prefix G D) u

theorem true_terminal (h : s.relation G D) (mg : Head s.m G) (md : Head s.n D) (u : Auxiliary) :
    Path s (terminal s G D u) ∧ Head 32 (terminal s G D u) := by
  obtain ⟨A,W,Y,run,hg,hd⟩ := stage_of_relation h mg md
  have hw : writeAux (s.prefix G D) u ∈ W := by
    rw [run.prefix hg hd mg md]
    exact old_mem _ _
  have hb := s.bounds
  have hh : Head 32 (G*D) := by
    have h' := mg.mul md (by omega) (by omega)
    rwa [s.sixth] at h'
  have ht : Head 32 (terminal s G D u) :=
    hh.add (by have := run.cap4 _ hw;omega)
  refine ⟨⟨ht.degree,A,W,Y,addRow Y (G*D),run,?_,?_⟩,ht⟩
  · exact ⟨G,hg,D,run.five.le hd,mg.monic,md.monic,mg.degree,md.degree,rfl⟩
  exact (addRow _ _).add_mem (newRow _ _) (oldRow (run.five.le hw))

theorem centered_iff (s : Kind) (P : ℝ[X]) :
    Path s P ∧ Head 32 P ↔ ∃ G D, Head s.m G ∧ Head s.n D ∧ s.relation G D ∧
      ∃ u, P = terminal s G D u := by
  constructor
  · rintro ⟨⟨_,A,W,Y,Z,h,hl,hP⟩,hp⟩
    obtain ⟨G,hg,D,hd,mg,md,hw⟩ := h.absorb hl hP hp
    rw [h.prefix hg hd mg md] at hw
    obtain ⟨u,hu⟩ := aux_exists hw
    exact ⟨G,D,mg,md,h.relation hg hd,u,by rw [terminal,hu,add_sub_cancel]⟩
  rintro ⟨G,D,mg,md,h,u,rfl⟩
  exact true_terminal h mg md u

lemma Kind.supports (s : Kind) : Supports s.m s.n s.relation := by
  cases s
  · exact supportsB
  exact supportsC

lemma Kind.cont_prefix {α : Type*} [TopologicalSpace α] (s : Kind)
    {F G : α → ℝ[X]} (hf : ContRows F) (hg : ContRows G) :
    Continuous (fun i => s.prefix (F i) (G i)) := by
  cases s
  · exact PairBReal.cont_solveBase hf hg
  exact PairCReal.cont_solveBase hf hg

end
end MultiplicationBudget.BCScalar
