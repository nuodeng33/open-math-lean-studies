import KSFullOffKoszulGrade

namespace KSOffKoszul
open Filter Topology KSKoszul KSHomotopy KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSConeRows (Family)
open KSDeflate (onePlain doublePlain)
open KSSlot (single paired position)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {ρ : V → V} {a b c d : V → ℂ}

theorem oneGood (s : germ p a) (t : germ p b) (x : Box M) :
    FiniteAt p (fun z => lower (a z) (b z) x) := by
  apply ((FiniteAt.scale s (.constant (lower (1:ℂ) 0 x))).add
      (FiniteAt.scale t (.constant (lower (0:ℂ) 1 x)))).equal
  exact Eventually.of_forall fun z => (separate (a z) (b z) x).symm

theorem minus {f : V → M} (h : FiniteAt p f) : FiniteAt p (fun z => -f z) :=
  h.linear (-LinearMap.id (R:=ℂ))

theorem twoGood (s : germ p a) (t : germ p b) (u : germ p c) (v : germ p d) (x : Both M) :
    FiniteAt p (fun z => two (a z) (b z) (c z) (d z) x) :=
  (minus (oneGood s t x)).add
    ((minus (oneGood u v (transpose ℂ x))).linear (transpose ℂ))

end
end KSOffKoszul