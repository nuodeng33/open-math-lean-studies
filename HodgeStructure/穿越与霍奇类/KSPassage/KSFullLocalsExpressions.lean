import KSFullLiftsReverse

namespace KSLocals
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ nice)
open KSSeed (Period)
open KSPlane (reset)
open KSSingle (move coords)
open KSBlock (residual oneD doubleD defaultD)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {f g : V → ℂ × ℂ}

def coordinates (f : V → ℂ × ℂ) :=
  nice (fun z => (f z).1) ∧ nice (fun z => (f z).2)

theorem residualTerms (b : Bool) (i : Period) : coordinates (fun z => residual z b i) := by
  constructor <;> apply nice.fromHol <;> simp only [KSBlock.residual,coords,Prod.fst_sub,Prod.snd_sub]
    <;> fun_prop

theorem resetTerms (b : Bool) (m : Γ) : coordinates (fun z => coords b (reset m z)) := by
  have e : ContDiff ℂ ω (reset m) := KSPlane.shiftAnalytic (-m,0)
  constructor <;> apply nice.fromHol <;> unfold coords <;> fun_prop

theorem single (h : coordinates f) (x : Box M) :
    FiniteAt p (fun z => D (f z) x) := by
  apply tuple
  intro i
  fin_cases i
  · exact .constant _
  · exact .scale (ofNice h.2 p) (.constant (x 0))
  · exact (FiniteAt.scale (ofNice h.1 p) (.constant (x 0))).neg
  exact (FiniteAt.scale (ofNice h.1 p) (.constant (x 1))).neg.sub
    (.scale (ofNice h.2 p) (.constant (x 2)))

theorem pair (a : coordinates f) (b : coordinates g) (x : Both M) :
    FiniteAt p (fun z => KSKoszul.product (f z) (g z) x) := by
  apply tuple
  intro i
  fin_cases i
  · exact (single b (x 0)).neg
  · exact (FiniteAt.scale (ofNice a.2 p) (.constant (x 0))).neg.add (single b (x 1))
  · exact (FiniteAt.scale (ofNice a.1 p) (.constant (x 0))).add (single b (x 2))
  exact ((FiniteAt.scale (ofNice a.1 p) (.constant (x 1))).add
    (.scale (ofNice a.2 p) (.constant (x 2)))).sub (single b (x 3))

end
end KSLocals