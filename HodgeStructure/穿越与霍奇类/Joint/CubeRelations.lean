import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
An integral extension for the four frequencies of a two-equation cell.
The target is any abelian group. No division in the target is used.
-/

namespace CubeRelations

variable {W Y I : Type*} [AddCommGroup W] [AddCommGroup Y]

structure Table (W Y : Type*) [AddCommGroup W] [AddCommGroup Y] where
  pair : W → W → Y
  twice : ∀ x : W, x + x = 0
  symm : ∀ a b, pair a b = pair b a
  diag : ∀ a, pair a a = pair a 0
  move : ∀ a b c, pair a b + pair (a+b) c + pair (b+c) 0 =
    pair b c + pair a (b+c) + pair (a+b) 0

namespace Table

variable (T : Table W Y)

def delta (a b : W) : Y := T.pair a b - T.pair (a+b) 0

theorem leftZero (a : W) : T.delta 0 a = 0 := by
  rw [delta, zero_add, T.symm 0 a, sub_self]

theorem rightZero (a : W) : T.delta a 0 = 0 := by
  rw [delta, add_zero, sub_self]

theorem swap (a b : W) : T.delta a b = T.delta b a := by
  rw [delta, delta, T.symm a b, add_comm a b]

theorem cocycle (a b c : W) :
    T.delta a b + T.delta (a+b) c = T.delta b c + T.delta a (b+c) := by
  unfold delta
  rw [add_assoc a b c]
  calc
    _ = T.pair a b + T.pair (a+b) c + T.pair (b+c) 0 -
        (T.pair (a+b) 0 + T.pair (b+c) 0 + T.pair (a+(b+c)) 0) := by abel
    _ = _ := by rw [T.move]; abel

structure Extension (T : Table W Y) where
  point : W
  value : Y

namespace Extension

variable {T}

theorem ext {x y : T.Extension} (ha : x.point = y.point) (hb : x.value = y.value) :
    x = y := by
  cases x
  cases y
  simp_all

instance : Zero T.Extension := ⟨⟨0, 0⟩⟩
instance : Add T.Extension :=
  ⟨fun x y => ⟨x.point + y.point, x.value + y.value + T.delta x.point y.point⟩⟩
instance : Neg T.Extension := ⟨fun x => ⟨x.point, -x.value - T.delta x.point x.point⟩⟩

instance : AddCommGroup T.Extension where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add x := by
    apply ext
    · exact zero_add _
    · change 0 + x.value + T.delta 0 x.point = x.value
      rw [zero_add, leftZero, add_zero]
  add_zero x := by
    apply ext
    · exact add_zero _
    · change x.value + 0 + T.delta x.point 0 = x.value
      rw [add_zero, rightZero, add_zero]
  add_comm x y := by
    apply ext
    · exact add_comm _ _
    · change x.value + y.value + T.delta x.point y.point =
        y.value + x.value + T.delta y.point x.point
      rw [add_comm x.value y.value, swap]
  add_assoc x y z := by
    apply ext
    · exact add_assoc _ _ _
    · change x.value + y.value + T.delta x.point y.point + z.value +
        T.delta (x.point+y.point) z.point =
        x.value + (y.value + z.value + T.delta y.point z.point) +
        T.delta x.point (y.point+z.point)
      calc
        _ = x.value + y.value + z.value +
            (T.delta x.point y.point + T.delta (x.point+y.point) z.point) := by abel
        _ = _ := by rw [cocycle]; abel
  neg_add_cancel x := by
    apply ext
    · exact T.twice _
    · change -x.value - T.delta x.point x.point + x.value + T.delta x.point x.point = 0
      abel

end Extension

def includeValue : Y →+ T.Extension :=
  AddMonoidHom.mk' (fun y => ⟨0,y⟩) (by
    intro a b
    apply Extension.ext
    · exact (add_zero _).symm
    · change a + b = a + b + T.delta 0 0
      rw [rightZero, add_zero])

theorem faithful : Function.Injective T.includeValue := by
  intro a b h
  exact congrArg Extension.value h

def lift (a : W) : T.Extension := ⟨a,0⟩

theorem liftAdd (a b : W) : T.lift a + T.lift b =
    T.lift (a+b) + T.includeValue (T.delta a b) := by
  apply Extension.ext
  · exact (add_zero _).symm
  · change 0 + 0 + T.delta a b = 0 + T.delta a b + T.delta (a+b) 0
    rw [rightZero, add_zero, zero_add, add_zero]

theorem half (a : W) :
    T.includeValue (T.pair a 0) =
      T.includeValue (T.pair 0 0) + T.lift a + T.lift a := by
  rw [add_assoc, liftAdd, T.twice, delta, T.twice, T.diag a, map_sub]
  change _ = _ + (0 + (_ - _))
  abel

theorem encode (a b : W) :
    T.includeValue (T.pair a b) =
      T.includeValue (T.pair 0 0) + T.lift a + T.lift b + T.lift (a+b) := by
  rw [add_assoc (T.includeValue _) (T.lift a), T.liftAdd a b, delta, map_sub,
    T.half (a+b)]
  abel

end Table

end CubeRelations
