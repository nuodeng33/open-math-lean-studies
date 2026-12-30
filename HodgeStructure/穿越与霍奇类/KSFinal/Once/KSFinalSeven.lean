import KSFinalOnceCost

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


abbrev Probe := {i : Fin 8 // i ≠ 2}
def first : Probe := ⟨1,by decide⟩

theorem seven : Fintype.card Probe = 7 := by decide +kernel

def hyperbola (d : ℚ) : ℚ × ℚ :=
  if d = 1 then (5/3,4/3) else ((d+1)/(d-1), 2/(d-1))

theorem hyperbola_eq (d : ℚ) :
    (hyperbola d).1 * (hyperbola d).1 - d*(hyperbola d).2 * (hyperbola d).2 = 1 ∧
      (hyperbola d).2 ≠ 0 := by
  rw [hyperbola]
  split
  · subst d
    norm_num
  · rename_i h
    have hd := sub_ne_zero.mpr h
    refine ⟨?_,div_ne_zero (by norm_num) hd⟩
    simp only
    field_simp
    ring

def coefficients (d : ℚ) (i : Probe) :=
  if i.val = 1 then ((0:ℚ),(1:ℚ)) else hyperbola (if i.val=0 then d else 1)

theorem coefficient_nonzero (d : ℚ) (i : Probe) : (coefficients d i).2 ≠ 0 := by
  rw [coefficients]
  split
  · exact one_ne_zero
  · exact (hyperbola_eq _).2

variable (L : Type*) [Field L] [CharZero L]
def axis (i : Fin 8) : Fin 8 → L := Pi.single i 1
def test (d : ℚ) (i : Probe) : Fin 8 → L :=
  ((coefficients d i).1:L) • axis L 1 + ((coefficients d i).2:L) • axis L i.val

omit [CharZero L] in
theorem test_first (d : ℚ) : test L d first = axis L 1 := by
  simp [test,coefficients,first]

theorem probe_norm (d : ℚ) (i : Probe) :
    vDot L d (test L d i) (test L d i) = 1 ∧
    vDot L d (axis L 2) (axis L 2) = 1 ∧ vDot L d (test L d i) (axis L 2) = 0 := by
  by_cases h : i.val = 1
  · have e : i = first := Subtype.ext h
    rw [e,test_first]
    norm_num [axis,vDot,Pi.single_apply]
  have a := (hyperbola_eq (if i.val=0 then d else 1)).1
  have ha := congrArg (Rat.castHom L) a
  rw [map_sub,map_mul,map_mul,map_mul,map_one] at ha
  let u := ((coefficients d i).1:L)
  let v := ((coefficients d i).2:L)
  have hu : u*u - ((if i.val=0 then d else 1 : ℚ):L) * v * v = 1 := by
    simpa only [u,v,coefficients,ite_eq_right h,show ∀ q : ℚ, Rat.castHom L q = (q:L) from fun q => rfl] using ha
  change vDot L d (u • axis L 1 + v • axis L i.val) (u • axis L 1 + v • axis L i.val) = 1 ∧
    _ ∧ vDot L d (u • axis L 1 + v • axis L i.val) (axis L 2) = 0
  have hn := i.property
  generalize i.val = k at h hn hu ⊢
  fin_cases k <;> norm_num at h <;> norm_num at hn <;>
    norm_num [axis,vDot,Pi.single_apply] at hu ⊢ <;> first | exact hu | linear_combination hu

end Actual

end
end KSFinal
