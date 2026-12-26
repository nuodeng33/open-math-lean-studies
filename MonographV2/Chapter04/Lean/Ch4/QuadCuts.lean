import Ch4.CutLaws
import Ch4.Quadratic

/-! The linear pivots and the discriminants of moving quadratics all
have finite sign partitions on the real parameter line. -/
namespace MultiplicationBudget.PairDecision
noncomputable section

def PolyQuad (f : ℝ → Quad) :=
  Poly (fun t => (f t).a) ∧ Poly (fun t => (f t).b) ∧ Poly (fun t => (f t).c)

variable {ι : Type} {q : ℝ → ι → Quad} {f : ℝ → Quad}

lemma PolyQuad.disc (h : PolyQuad f) : Poly (fun t => (f t).disc) :=
  (h.2.1.pow 2).sub (((Poly.const 4).mul h.1).mul h.2.2)

lemma PolyQuad.realTest (h : PolyQuad f) : Cuts (fun t => (f t).realTest) := by
  have z := Poly.const 0
  exact ((h.1.eq z).and ((h.2.1.ne z).or (h.2.2.eq z))).or
    ((h.1.ne z).and (z.le h.disc))

lemma PolyQuad.positiveTest (h : PolyQuad f) : Cuts (fun t => (f t).positiveTest) := by
  have z := Poly.const 0
  exact ((h.1.eq z).and (((h.2.1.eq z).and (h.2.2.eq z)).or ((h.2.1.mul h.2.2).lt z))).or
    ((h.1.ne z).and ((z.le h.disc).and
      (((h.1.mul h.2.1).lt z).or ((h.1.mul h.2.2).lt z))))

def PolyList (q : ℝ → ι → Quad) := ∀ i, PolyQuad (fun t => q t i)

lemma PolyList.linB (h : PolyList q) (i j : ι) :
    Poly (fun t => linB (q t) i j) :=
  ((h i).1.mul (h j).2.1).sub ((h j).1.mul (h i).2.1)

lemma PolyList.linC (h : PolyList q) (i j : ι) :
    Poly (fun t => linC (q t) i j) :=
  ((h i).1.mul (h j).2.2).sub ((h j).1.mul (h i).2.2)

lemma PolyList.ratio [Fintype ι] (h : PolyList q) {b c : ℝ → ℝ} (hb : Poly b) (hc : Poly c) :
    Cuts (fun t => ratio (q t) (b t) (c t)) := by
  apply Cuts.and (hb.ne (Poly.const 0))
  apply Cuts.forall_finite
  intro i
  exact (((((h i).1.mul (hc.pow 2)).sub (((h i).2.1.mul hb).mul hc))).add
    ((h i).2.2.mul (hb.pow 2))).eq (Poly.const 0)

lemma PolyList.commonTest [Fintype ι] (h : PolyList q) : Cuts (fun t => commonTest (q t)) := by
  have z := Poly.const 0
  unfold MultiplicationBudget.PairDecision.commonTest
  apply Cuts.or
  · apply Cuts.forall_finite
    intro i
    exact ((h i).1.eq z).and (((h i).2.1.eq z).and ((h i).2.2.eq z))
  apply Cuts.or
  · apply Cuts.exists_finite
    intro i
    exact ((h i).1.eq z).and (h.ratio (h i).2.1 (h i).2.2)
  apply Cuts.or
  · apply Cuts.exists_finite
    intro i
    apply Cuts.exists_finite
    intro j
    exact h.ratio (h.linB i j) (h.linC i j)
  apply Cuts.exists_finite
  intro i
  apply Cuts.and ((h i).1.ne z)
  apply Cuts.and (h i).realTest
  apply Cuts.forall_finite
  intro j
  exact ((h.linB i j).eq z).and ((h.linC i j).eq z)

#print axioms PolyQuad
#print axioms PolyQuad.disc
#print axioms PolyQuad.realTest
#print axioms PolyQuad.positiveTest
#print axioms PolyList
#print axioms PolyList.linB
#print axioms PolyList.linC
#print axioms PolyList.ratio
#print axioms PolyList.commonTest
end
end MultiplicationBudget.PairDecision
