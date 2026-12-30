import KSFullDescent

namespace KSKoszul
open KSLocal

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f g : R × R}

theorem combinedMap (u : M →ₗ[R] N) {x : M} (h : combined f g x) :
    combined f g (u x) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  exact ⟨u a,u b,u c,u d,by simp only [map_add,map_smul]⟩

theorem combinedApplied {u : M →ₗ[R] N} (h : combined f g u) (x : M) :
    combined f g (u x) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  exact ⟨a x,b x,c x,d x,rfl⟩

theorem combinedFree [Module.Free R M] (u : M →ₗ[R] N) :
    combined f g u ↔ ∀ x, combined f g (u x) := by
  constructor
  · exact combinedApplied
  intro h
  let e := Module.Free.chooseBasis R M
  choose a b c d r using fun i => h (e i)
  refine ⟨e.constr R a,e.constr R b,e.constr R c,e.constr R d,?_⟩
  apply e.ext
  intro i
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.Basis.constr_basis,r]

theorem combinedPi {I : Type*} (F : I → M) :
    combined f g F ↔ ∀ i, combined f g (F i) := by
  constructor
  · rintro ⟨a,b,c,d,rfl⟩ i
    exact ⟨a i,b i,c i,d i,rfl⟩
  intro h
  choose a b c d r using h
  exact ⟨a,b,c,d,funext r⟩

theorem combinedMatrix {I : Type*} (F : PairBox I R) :
    combined f g F ↔ ∀ i j, combined f g (F i j) := by
  constructor
  · rintro ⟨a,b,c,d,rfl⟩ i j
    exact ⟨a i j,b i j,c i j,d i j,rfl⟩
  intro h
  choose a b c d r using h
  exact ⟨Matrix.of a,Matrix.of b,Matrix.of c,Matrix.of d,Matrix.ext r⟩

structure Support (f g : R × R) (S : Type*) [CommRing S] where
  π : R →+* S
  kernel : ∀ t : R, π t = 0 ↔ combined f g t

namespace Support
variable {S : Type*} [CommRing S] {I : Type*} (P : Support f g S)

def matrices : PairBox I R →+ PairBox I S where
  toFun F := Matrix.of fun i j => P.π (F i j)
  map_zero' := by ext i j; simp
  map_add' := by intro F G; ext i j; simp

theorem matrixZero (F : PairBox I R) :
    P.matrices F = 0 ↔ combined f g F := by
  rw [combinedMatrix,←Matrix.ext_iff]
  simp only [matrices,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.of_apply,Matrix.zero_apply,
    P.kernel]

theorem matrixOne [DecidableEq I] : P.matrices (1:PairBox I R) = 1 := by
  ext i j
  by_cases e : i = j <;> simp [matrices,Matrix.one_apply,e]

theorem maps [Module.Free R M] (F G : M →ₗ[R] PairBox I R) :
    combined f g (F-G) ↔ ∀ x, P.matrices (F x) = P.matrices (G x) := by
  rw [combinedFree]
  simp only [LinearMap.sub_apply,←P.matrixZero,map_sub,sub_eq_zero]

theorem values [Module.Free R M] (F G : M →ₗ[R] R) :
    combined f g (F-G) ↔ ∀ x, P.π (F x) = P.π (G x) := by
  rw [combinedFree]
  simp only [LinearMap.sub_apply,←P.kernel,map_sub,sub_eq_zero]

theorem tensors (F G : FourBox I R) :
    combined f g (F-G) ↔ ∀ i j k l, P.π (F i j k l) = P.π (G i j k l) := by
  simp only [combinedPi,Pi.sub_apply,←P.kernel,map_sub,sub_eq_zero]

end Support
end KSKoszul
