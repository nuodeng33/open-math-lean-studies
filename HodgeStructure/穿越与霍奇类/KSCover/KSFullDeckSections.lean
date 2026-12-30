import KSFullDeckMaps

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A : Type} [AddCommGroup A] [Module ℂ A]
open KSKoszul

def fields (A : Type) [AddCommGroup A] [Module ℂ A] : Submodule R (V → A) where
  carrier := {F | reg F}
  zero_mem' := const 0
  add_mem' := fun a b => addReg a b
  smul_mem' := fun r _ u => scale (whole r) u

abbrev Sec (A : Type) [AddCommGroup A] [Module ℂ A] := ↥(fields A)

theorem analytic (p : Sec A) : reg p.val := p.property

def coeff (φ : A →ₗ[ℂ] ℂ) (p : Sec A) : R := ⟨_,analytic p φ⟩

def coordinates {J : Type} [Fintype J] (b : Module.Basis J ℂ A) :
    Sec A ≃ₗ[R] (J → R) where
  toFun p i := coeff (b.coord i) p
  invFun q := ⟨fun x => ∑ i, (q i).val x • b i,
    sumReg (fun i x => (q i).val x • b i) (fun i => scale (whole _) (const _))⟩
  map_add' := by
    intro p q
    funext i
    apply Subtype.ext
    funext x
    exact map_add (b.coord i) (p.val x) (q.val x)
  map_smul' := by
    intro c p
    funext i
    apply Subtype.ext
    funext x
    exact map_smul (b.coord i) (c.val x) (p.val x)
  left_inv := by
    intro p
    apply Subtype.ext
    funext x
    exact b.sum_repr (p.val x)
  right_inv := by
    intro q
    funext i
    apply Subtype.ext
    funext x
    change b.coord i (∑ j, (q j).val x • b j) = _
    classical
    simp [map_sum,Module.Basis.coord_apply,Finsupp.single_apply]

variable (A) [FiniteDimensional ℂ A]

def localChart : KSKoszul.Chart where
  R := R
  M := Sec A
  ring := inferInstance
  group := inferInstance
  action := inferInstance
  f := f
  g := g
  regular := sequenceBack (coordinates (Module.finBasis ℂ A)) (sequencePi sequence _)

variable {A}

theorem onPlane (p : Sec A) :
    combined f g p ↔ ∀ x, plane x → p.val x = 0 := by
  let b := Module.finBasis ℂ A
  let e := coordinates b
  constructor
  · intro h x t
    have a : combined f g (e p) := combinedMap e.toLinearMap h
    apply b.forall_coord_eq_zero_iff.mp
    exact fun i => (kernel _).mp ((combinedPi _).mp a i) x t
  intro h
  have a : combined f g (e p) := by
    apply (combinedPi _).mpr
    intro i
    apply (kernel _).mpr
    intro x t
    change b.coord i (p.val x) = 0
    rw [h x t,map_zero]
  simpa using combinedMap e.symm.toLinearMap a

theorem distinct (p q : Sec A) :
    combined f g (p-q) ↔ ∀ x, plane x → p.val x = q.val x := by
  rw [onPlane]
  exact forall_congr' fun x => forall_congr' fun _ => sub_eq_zero

end
end KSDeck