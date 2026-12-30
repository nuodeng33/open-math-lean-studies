import KSFinalGBracket

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


namespace Shape
variable (s : Shape m r)

def rotations := Submodule.span ℚ
  {x : Mat m r ℚ | ∃ i j, i≠j ∧ x=s.rot i j}

theorem in_rot (i j : Axis m r) : s.rot i j ∈s.rotations := by
  by_cases h : i = j
  · subst i
    rw [s.rot_self]
    exact s.rotations.zero_mem
  exact Submodule.subset_span ⟨i,j,h,rfl⟩

theorem near (i j k : Axis m r) (hij : i≠j) (hik : i≠k) :
    br (s.rot i j) (s.rot i k) ∈ s.rotations := by
  rw [s.same_start i j k hij hik]
  exact s.rotations.neg_mem (s.rotations.smul_mem _ (s.in_rot _ _))

theorem rot_closed (i j k l : Axis m r) (hij : i≠j) (hkl : k≠l) :
    br (s.rot i j) (s.rot k l) ∈ s.rotations := by
  by_cases ha : i=k
  · subst k
    exact s.near _ _ _ hij hkl
  by_cases hb : i=l
  · subst l
    rw [s.rot_flip k i,br_neg_right]
    exact (s.rotations).neg_mem (s.near _ _ _ hij ha)
  by_cases hc : j=k
  · subst k
    rw [s.rot_flip i j,br_neg_left]
    exact (s.rotations).neg_mem (s.near _ _ _ hij.symm hkl)
  by_cases he : j=l
  · subst l
    rw [s.rot_flip i j,s.rot_flip k j,br_neg_left,br_neg_right,neg_neg]
    exact s.near _ _ _ hij.symm hc
  rw [s.unequal i j k l ha hb hc he]
  exact (s.rotations).zero_mem

theorem rotations_closed : closed s.rotations := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i,j,hij,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem b h =>
      obtain ⟨k,l,hkl,rfl⟩ := h
      exact s.rot_closed i j k l hij hkl
    | zero =>
      rw [br,mul_zero,zero_mul,sub_zero]
      exact (s.rotations).zero_mem
    | add a b _ _ ha hb =>
      rw [br_add']
      exact (s.rotations).add_mem ha hb
    | smul r a _ ha =>
      rw [br_scale']
      exact (s.rotations).smul_mem _ ha
  | zero =>
    rw [br,mul_zero,zero_mul,sub_zero]
    exact (s.rotations).zero_mem
  | add a b _ _ ha hb =>
    rw [br_add]
    exact (s.rotations).add_mem ha hb
  | smul r a _ ha =>
    rw [br_scale]
    exact (s.rotations).smul_mem _ ha

end Shape

end Standard
end
end KSFinal
