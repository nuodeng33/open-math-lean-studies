import ArcadeCover
import Mathlib.Algebra.Module.Pi

namespace AbelSurface
open Finset

variable {V : Type*} [AddCommGroup V]
def basis4 (i : Fin 4) (k : Fin 4) : ℤ := if k=i then 1 else 0

structure Frame (V : Type*) [AddCommGroup V] where
  a : V →+ ℤ
  y : V →+ (Fin 4 → ℤ)
  lift : Fin 4 → V
  cut : ∀ i, a (lift i) = 0
  unit : ∀ i, y (lift i) = basis4 i

def Frame.part (D : Frame V) (x : V) := ∑ i : Fin 4, (D.y x i) • D.lift i

theorem in_cut (D : Frame V) (x : V) : D.a (D.part x) = 0 := by
  simp [Frame.part,map_sum,map_zsmul,D.cut]

theorem projected (D : Frame V) (x : V) : D.y (D.part x) = D.y x := by
  simp only [Frame.part,map_sum,map_zsmul,D.unit]
  funext k
  simp [basis4]

def tested (D : Frame V) (f : V →+ ℚ) :=
  ∀ (i : Fin 4) (v : V), D.a v = 0 → D.y v = basis4 i → whole (f v)

theorem kernel_test (D : Frame V) (f : V →+ ℚ) (h : tested D f)
    (x : V) (a : D.a x = 0) (b : D.y x = 0) : whole (f x) := by
  have hr := h 0 (x+D.lift 0)
    (by rw [map_add,a,D.cut,zero_add]) (by rw [map_add,b,D.unit,zero_add])
  have ht := closed_sub hr (h 0 _ (D.cut 0) (D.unit 0))
  rwa [map_add,add_sub_cancel_right] at ht

end AbelSurface
