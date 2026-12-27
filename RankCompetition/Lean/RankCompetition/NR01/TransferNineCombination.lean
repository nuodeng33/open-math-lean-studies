module

public import RankCompetition.NR01.TransferNinePanel
public import RankCompetition.NR01.TransferNineQuad

/-! Alternating three-by-three minors give a vector in
the original subspace. Its four coordinates are the
corresponding signed minors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice RankCompetition.NR01.Gale.Flag
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine.Signs

variable {V : Submodule ℝ E} (C : Panel V) (p : Equiv.Perm Label) (q : Quad)

def vector : E :=
  minor C p q.b q.c q.d • delta p q.a - minor C p q.a q.c q.d • delta p q.b +
  minor C p q.a q.b q.d • delta p q.c - minor C p q.a q.b q.c • delta p q.d

lemma vector_mem : vector C p q ∈ V := by
  apply C.inside <;> simp only [vector,minor,map_sub,map_add,map_smul,smul_eq_mul] <;> ring

lemma vector_eq (i : Label) :
    vector C p q i =
      (if p i = q.a then minor C p q.b q.c q.d else 0) -
      (if p i = q.b then minor C p q.a q.c q.d else 0) +
      (if p i = q.c then minor C p q.a q.b q.d else 0) -
      (if p i = q.d then minor C p q.a q.b q.c else 0) := by
  simp [vector,Pi.smul_apply,delta_apply]

structure Narrow (q : Quad) (p : Equiv.Perm Label) (x : E) : Prop where
  off : ∀ j, ¬q.contains (p j) → x j = 0

lemma vector_narrow : Narrow q p (vector C p q) := by
  constructor
  intro i hi
  simp only [Quad.contains,not_or] at hi
  simp [vector_eq,hi]

lemma components (hq : q.good) :
    vector C p q (p.symm q.a) = minor C p q.b q.c q.d ∧
    vector C p q (p.symm q.b) = -minor C p q.a q.c q.d ∧
    vector C p q (p.symm q.c) = minor C p q.a q.b q.d ∧
    vector C p q (p.symm q.d) = -minor C p q.a q.b q.c := by
  obtain ⟨ha,hb,hc⟩ := hq
  simp [vector_eq,ha.ne,hb.ne,hc.ne,(ha.trans hb).ne,(hb.trans hc).ne,
    ((ha.trans hb).trans hc).ne,ha.ne',hb.ne',hc.ne',(ha.trans hb).ne',
    (hb.trans hc).ne',((ha.trans hb).trans hc).ne']

end RankCompetition.NR01.Odd.Nine.Signs
