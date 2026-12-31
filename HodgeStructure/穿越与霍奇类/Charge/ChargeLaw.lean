import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! An integral comparison law for two different kinds of labels. -/
namespace Charge
variable {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]

structure Law (A Y : Type*) [AddCommGroup A] [AddCommGroup Y] where
  pair : A → A → Y
  zero : ∀ a, pair a 0 = 0
  symm : ∀ a b, pair a b = pair b a
  move : ∀ a b c, pair a b + pair (a+b) c = pair b c + pair a (b+c)

structure Ext (D : Law A Y) where
  label : A
  value : Y

variable (D : Law A Y)

theorem left_zero (a : A) : D.pair 0 a = 0 := (D.symm _ _).trans (D.zero a)

theorem ext_equal {u v : Ext D} (a : u.label = v.label)
    (b : u.value = v.value) : u = v := by
  cases u
  cases v
  simp_all

instance : Zero (Ext D) := ⟨⟨0,0⟩⟩
instance : Add (Ext D) :=
  ⟨fun x y => ⟨x.label+y.label, x.value+y.value+D.pair x.label y.label⟩⟩
instance : Neg (Ext D) :=
  ⟨fun x => ⟨-x.label,-x.value-D.pair (-x.label) x.label⟩⟩

instance extension : AddCommGroup (Ext D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add x := by
    apply ext_equal
    · exact zero_add _
    · change 0+x.value+D.pair 0 x.label = x.value
      rw [zero_add, left_zero, add_zero]
  add_zero x := by
    apply ext_equal
    · exact add_zero _
    · change x.value+0+D.pair x.label 0 = x.value
      rw [add_zero, D.zero, add_zero]
  add_comm x y := by
    apply ext_equal
    · exact add_comm _ _
    · change x.value+y.value+D.pair x.label y.label =
        y.value+x.value+D.pair y.label x.label
      rw [add_comm x.value, D.symm]
  neg_add_cancel x := by
    apply ext_equal
    · exact neg_add_cancel _
    · change -x.value-D.pair (-x.label) x.label+x.value+D.pair (-x.label) x.label = 0
      abel
  add_assoc x y z := by
    apply ext_equal
    · exact add_assoc _ _ _
    · change x.value+y.value+D.pair x.label y.label+z.value+
        D.pair (x.label+y.label) z.label =
        x.value+(y.value+z.value+D.pair y.label z.label)+
        D.pair x.label (y.label+z.label)
      calc
        _ = x.value+y.value+z.value+
            (D.pair x.label y.label+D.pair (x.label+y.label) z.label) := by abel
        _ = _ := by rw [D.move]; abel

def put : Y →+ Ext D :=
  AddMonoidHom.mk' (fun y => ⟨0,y⟩) (by
    intro x y
    apply ext_equal
    · exact (add_zero _).symm
    · change x+y = x+y+D.pair 0 0
      rw [D.zero, add_zero])

theorem faithful : Function.Injective (put D) := by
  intro x y h
  exact congrArg Ext.value h

def token (x : A) : Ext D := ⟨x,0⟩

theorem token_zero : token D 0 = 0 := rfl

theorem merge (a b : A) :
    put D (D.pair a b) = token D a + token D b - token D (a+b) := by
  rw [eq_sub_iff_add_eq]
  apply ext_equal
  · exact zero_add _
  · change D.pair a b+0+D.pair 0 (a+b) = 0+0+D.pair a b
    rw [left_zero, add_zero, add_zero, zero_add, zero_add]

theorem reverse (a : A) :
    token D (-a) = put D (D.pair a (-a)) - token D a := by
  rw [merge, add_neg_cancel, token_zero]
  abel

theorem encode (a b : A) :
    put D (D.pair a b + D.pair (a+b) (-(a+b))) =
      token D a + token D b + token D (-(a+b)) := by
  rw [map_add, reverse D (a+b), merge D a b]
  abel

end Charge
