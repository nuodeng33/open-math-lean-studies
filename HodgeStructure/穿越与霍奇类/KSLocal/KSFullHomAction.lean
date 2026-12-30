import KSFullHom
import Mathlib.Algebra.Module.LinearMap.Basic

namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def columns (H : Both M) (x : Box R) :=
  x 0 • H 0 + x 1 • H 1 + x 2 • H 2 + x 3 • H 3

def axis (R : Type*) [CommRing R] (i : Fin 4) : Box R :=
  fun j => if i = j then 1 else 0

def unpack (A : Box R →ₗ[R] Box M) : Both M :=
  fun i => A (axis R i)

theorem axisValue (H : Both M) (i : Fin 4) : columns H (axis R i) = H i := by
  fin_cases i <;> simp [columns,axis]

theorem linearColumns (A : Box R →ₗ[R] Box M) (x : Box R) : columns (unpack A) x = A x := by
  have e : x 0 • axis R 0 + x 1 • axis R 1 + x 2 • axis R 2 + x 3 • axis R 3 = x := by
    funext i
    fin_cases i <;> simp [axis]
  rw [columns]
  simp only [unpack,←map_smul,←map_add,e]

def pack (H : Both M) : Box R →ₗ[R] Box M where
  toFun := columns H
  map_add' := by
    intro x y
    simp only [columns,Pi.add_apply,add_smul]
    abel
  map_smul' := by
    intro r x
    simp only [columns,Pi.smul_apply,RingHom.id_apply,smul_add,smul_smul,smul_eq_mul]

theorem paritySub (x y : Box M) : parity (x-y) = parity x - parity y := by
  funext i
  fin_cases i <;> simp [parity] <;> abel

theorem actionDifferential (f g : R × R) (H : Both M) (x : Box R) :
    columns (homD f g H) x =
      D g (columns H x) - parity (columns H (parity (D f x))) := by
  have v : parity (D f x) = ![0,-(f.2*x 0),f.1*x 0,-(f.1*x 1)-f.2*x 2] := by
    funext i
    fin_cases i <;> simp [D,parity]
  rw [v]
  simp [columns, homD,plusD,scaleD,parityAdd,paritySub,parityScale,smul_add,smul_sub]
  rw [show parity (-((f.2*x 0) • H 1)) = -((f.2*x 0) • parity (H 1)) by
     rw [←neg_one_smul R,parityScale,parityScale,neg_one_smul]]
  module

theorem columnsLin (H G : Both M) (x : Box R) :
    columns (H+G) x = columns H x + columns G x := by
  simp only [columns,Pi.add_apply,smul_add]
  abel

theorem slotAction (t : M) (x : Box R) : columns (slot t) x = bottom (x 0 • t) := by
  simp [columns,slot,bscale]

theorem concentrated {f g : R × R} (hs : Sequence f g M) (A : Box R →ₗ[R] Box M)
    (hc : ∀ x, D g (A x) - parity (A (parity (D f x))) = 0) :
    ∃ B : Box R →ₗ[R] Box M, ∃ t, ∀ x,
      A x = (D g (B x) - parity (B (parity (D f x)))) + bottom (x 0 • t) := by
  have cyc : homD f g (unpack A) = 0 := by
    funext i
    rw [←axisValue (R:=R) (homD f g (unpack A)) i,actionDifferential,linearColumns,linearColumns,hc]
    rfl
  obtain ⟨H,t,e⟩ := homNormal hs _ cyc
  refine ⟨pack H,t,fun x => ?_⟩
  rw [←linearColumns A x,e,columnsLin,actionDifferential,slotAction]
  rfl

end KSKoszul
