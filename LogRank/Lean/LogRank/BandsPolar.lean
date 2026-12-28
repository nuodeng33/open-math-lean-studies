module

public import LogRank.BandsSchedule

/-! The six ordered cubic coefficients from one Boolean finite difference. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


abbrev single (x : V) : Key V 3 := ⟨[x],by simp⟩
abbrev two (x y : V) : Key V 3 := ⟨[x,y],by simp⟩
abbrev three (x y z : V) : Key V 3 := ⟨[x,y,z],by simp⟩
def e (x u : V) : ℝ := if u = x then 1 else 0
def cell (x y z : V) : Key V 3 → ℝ := Pi.single (three x y z) 1
def triple (x y z : V) : Key V 3 → ℝ :=
  cell x y z + cell x z y + cell y x z + cell y z x + cell z x y + cell z y x

omit [Fintype V] in
theorem cell_read (x y z a b c : V) :
    cell x y z (three a b c) = e x a * e y b * e z c := by
  simp only [cell,Pi.single_apply,Subtype.ext_iff,three,List.cons.injEq,and_true,e]
  by_cases ha : a = x <;> by_cases hb : b = y <;> by_cases hc : c = z <;>
    simp [ha,hb,hc]

omit [Fintype V] in
theorem polar (x y z : V) :
    triple x y z =
      Jet.eval (e x + e y + e z) - Jet.eval (e x + e y) - Jet.eval (e x + e z) -
      Jet.eval (e y + e z) + Jet.eval (e x) + Jet.eval (e y) + Jet.eval (e z) -
      Jet.eval 0 := by
  funext a
  obtain ⟨w,h⟩ := a
  match w with
  | [] => simp [triple,cell,three,Jet.eval]
  | [i] => simp [triple,cell,three,Jet.eval]; ring
  | [i,j] => simp [triple,cell,three,Jet.eval]; ring
  | [i,j,k] =>
    change triple x y z (three i j k) = _
    simp only [triple,Pi.add_apply,Pi.sub_apply,cell_read,Jet.eval,Pi.zero_apply,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  | _::_::_::_::_ => simp at h; omega

end LogRank.Bands
