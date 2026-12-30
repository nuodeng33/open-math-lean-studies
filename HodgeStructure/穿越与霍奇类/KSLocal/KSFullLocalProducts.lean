import KSFullSixPaths
import KSFullCoordinates

namespace KSLocal
open KSKoszul Finset

variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]

def emit (s : Bool) : PairBox I K →ₗ[K] FourBox I K where
  toFun := if s then cup₄ else cup₁
  map_add' := by
    intro A B
    funext i j k l
    cases s <;> simp [cup₁,cup₄,add_mul,mul_add]
  map_smul' := by
    intro r A
    funext i j k l
    cases s <;> simp [cup₁,cup₄,mul_assoc,mul_left_comm]

def absorb (s : Bool) : FourBox I K →ₗ[K] PairBox I K where
  toFun := if s then cap₃ else cap₂
  map_add' := by
    intro A B
    cases s
    · exact cap₂_add A B
    · exact cap₃_add A B
  map_smul' := by
    intro r A
    ext i j
    cases s <;> simp [cap₂,cap₃,mul_sum]

/-- In the second full support the input pairing positions are
interchanged. The output pairing positions stay in their order. -/
def path (p i j : Bool) : Module.End K (PairBox I K) :=
   (absorb j).comp (emit (p ^^ i))

theorem path_unit (p i j : Bool) :
    path p i j = LinearMap.id (M:=PairBox I K) (R:=K) := by
  apply LinearMap.ext
  intro F
  change (if j then cap₃ else cap₂) ((if p ^^ i then cup₄ else cup₁) F) = F
  obtain ⟨a,b,c,d⟩ := mixed F
  split_ifs <;> assumption

theorem routes (p i j : Bool) (x : Box (PairBox I K)) :
    bottom (absorb j (emit (p ^^ i) (x 0))) = top (path p i j) x :=
  composition _ _ x

theorem equalRoutes (i j : Bool) (x : Box (PairBox I K)) :
    bottom (absorb j (emit (false ^^ i) (x 0))) -
    bottom (absorb j (emit (true ^^ i) (x 0))) = 0 := by
  rw [routes,routes,path_unit,path_unit,sub_self]

theorem localResidue {R : Type*} [CommRing R] [Nontrivial R]
    (π : K →+* R) (f g : K × K) (hf : π f.1 = 0 ∧ π f.2 = 0)
    (hg : π g.1 = 0 ∧ π g.2 = 0) (k : I) (p i j : Bool) :
    ¬∃ h : Odd K (PairBox I K) (PairBox I K), boundary f g h = top (path p i j) := by
  rw [middleQuotient,path_unit]
  rintro ⟨a,b,c,d,h⟩
  have e := congrArg (fun F : Module.End K (PairBox I K) => π (F 1 k k)) h
  simp [hf.1,hf.2,hg.1,hg.2] at e

noncomputable section
variable (K₀ : Type*) [Field K₀]

theorem nonzeroOverChart (k : I) (p i j : Bool) :
    ¬∃ h : Odd (Local K₀) (PairBox I (Local K₀)) (PairBox I (Local K₀)),
        boundary (f₀ K₀) (g₀ K₀) h = top (path p i j) := by
  exact localResidue (MvPolynomial.eval (fun _ : Fin 8 => (0:K₀))) _ _
    (by simp [f₀]) (by simp [g₀]) k _ _ _

end
end KSLocal
