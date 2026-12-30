import KSFinalComplexTypes
import Mathlib.Topology.Instances.Matrix

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


def basic (d : ℚ) (i j : Fin 8) := eV d i * eV d j
def rotations (d : ℚ) := Submodule.span ℚ
  {x : QMat | ∃ i j : Fin 8, i≠j ∧ x=basic d i j}

theorem in_rot (i j : Fin 8) (h : i≠j) : basic d i j ∈ rotations d :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

theorem swapped (i j : Fin 8) (h : i≠j) : basic d i j = -basic d j i :=
  eV_anti d i j h

theorem br_neg_right (x y : QMat) : br x (-y) = -br x y := by
  rw [br,br,mul_neg,neg_mul,neg_sub_neg,neg_sub]

theorem br_neg_left (x y : QMat) : br (-x) y = -br x y := by
  rw [br,br,neg_mul,mul_neg,neg_sub_neg,neg_sub]

def rotationsOn (d : ℚ) (U : Set (Fin 8)) := Submodule.span ℚ
  {x : QMat | ∃ i j : Fin 8, i∈U ∧ j∈U ∧ i≠j ∧ x=basic d i j}

theorem in_rot_on (U : Set (Fin 8)) (i j : Fin 8) (hi : i∈U) (hj : j∈U) (h : i≠j) :
    basic d i j ∈ rotationsOn d U :=
  Submodule.subset_span ⟨i,j,hi,hj,h,rfl⟩

theorem same_start (U : Set (Fin 8)) (i j k : Fin 8) (hj : j∈U) (hk : k∈U) (hij : i≠j) (hik : i≠k) :
    br (basic d i j) (basic d i k) ∈ rotationsOn d U := by
  by_cases h : j=k
  · subst j
    rw [br,sub_self]
    exact (rotationsOn d U).zero_mem
  rw [br,basic,basic,
    fst_equal _ _ _ _ (eV_square _ _) (eV_anti _ _ _ hij),
    fst_equal _ _ _ _ (eV_square _ _) (eV_anti _ _ _ hik)]
  exact (rotationsOn d U).sub_mem ((rotationsOn d U).smul_mem _ (in_rot_on _ _ _ hj hk h))
    ((rotationsOn d U).smul_mem _ (in_rot_on _ _ _ hk hj (Ne.symm h)))

theorem basic_closed (U : Set (Fin 8)) (i j k l : Fin 8)
    (hi : i∈U) (hj : j∈U) (hk : k∈U) (hl : l∈U) (hij : i≠j) (hkl : k≠l) :
    br (basic d i j) (basic d k l) ∈ rotationsOn d U := by
  by_cases ha : i=k
  · subst k
    exact same_start _ _ _ _ hj hl hij hkl
  by_cases hb : i=l
  · subst l
    rw [swapped k i hkl,br_neg_right]
    exact (rotationsOn d U).neg_mem (same_start _ _ _ _ hj hk hij ha)
  by_cases hc : j=k
  · subst k
    rw [swapped i j hij,br_neg_left]
    exact (rotationsOn d U).neg_mem (same_start _ _ _ _ hi hl hij.symm hkl)
  by_cases he : j=l
  · subst l
    rw [swapped i j hij,swapped k j hkl,br_neg_left,br_neg_right,neg_neg]
    exact same_start _ _ _ _ hi hk hij.symm hc
  rw [br,basic,basic,TwoPairs.disjoint _ _ _ _ (eV_anti d _ _ ha)
    (eV_anti d _ _ hb) (eV_anti d _ _ hc) (eV_anti d _ _ he),sub_self]
  exact (rotationsOn d U).zero_mem

theorem rotations_on_closed (d : ℚ) (U : Set (Fin 8)) : closed (rotationsOn d U) := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem b h =>
      obtain ⟨k,l,hk,hl,hkl,rfl⟩ := h
      exact basic_closed U i j k l hi hj hk hl hij hkl
    | zero =>
      rw [br,mul_zero,zero_mul,sub_zero]
      exact (rotationsOn d U).zero_mem
    | add a b _ _ ha hb =>
      rw [show br (basic d i j) (a+b)=br (basic d i j) a + br (basic d i j) b
          from map_add (byAd _) a b]
      exact (rotationsOn d U).add_mem ha hb
    | smul r a _ ha =>
      rw [show br (basic d i j) (r • a)=r • br (basic d i j) a
          from map_smul (byAd _) r a]
      exact (rotationsOn d U).smul_mem _ ha
  | zero =>
    rw [br,mul_zero,zero_mul,sub_zero]
    exact (rotationsOn d U).zero_mem
  | add a b _ _ ha hb =>
    rw [br_add]
    exact (rotationsOn d U).add_mem ha hb
  | smul r a _ ha =>
    rw [br_scale]
    exact (rotationsOn d U).smul_mem _ ha

theorem rotations_closed (d : ℚ) : closed (rotations d) := by
  simpa only [rotationsOn,rotations,Set.mem_univ,true_and] using
    rotations_on_closed d Set.univ

end Budget
end
end KSFinal
