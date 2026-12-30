import KSFullSpecializeOperators

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

variable (p : V) (b : Bool)

theorem one (x y : Box (Family Period)) :
    D (singlePair p b) (fun i => germs Period (x i)) = (fun i => germs Period (y i)) ↔
    ∀ᶠ z in 𝓝 0, ∀ j, D (KSBlock.residual (z+p) b j) (fun i => read z j (x i)) =
      (fun i => read z j (y i)) := by
  rw [singlePair,←scalar,←oneMap,oneEq]
  simp only [oneMap,parameter,id_eq,KSBlock.residual]

theorem left (z : V) (j : Γ) :
    (read z j (parameters p false Prod.fst).1,read z j (parameters p false Prod.fst).2) =
      KSSingle.coords false (KSPlane.reset j (z+p)) := by
  rw [parameter,physical]
  rfl

theorem right (z : V) (j : Γ) :
    (read z j (parameters p true Prod.snd).1,read z j (parameters p true Prod.snd).2) =
      KSSingle.coords true (KSPlane.reset j (z+p)) := by
  rw [parameter,physical]
  rfl

theorem two (x y : Both (Family Γ)) :
    product (f p) (g p) (fun i l => germs Γ (x i l)) = (fun i l => germs Γ (y i l)) ↔
    ∀ᶠ z in 𝓝 0, ∀ j, KSDeflate.doublePlain (z+p) j (fun i l => read z j (x i l)) =
      (fun i l => read z j (y i l)) := by
  rw [f,g,←scalar,←scalar,←twoMap,twoEq]
  simp only [twoMap,left,right]
  rfl

end
end KSSpecialize