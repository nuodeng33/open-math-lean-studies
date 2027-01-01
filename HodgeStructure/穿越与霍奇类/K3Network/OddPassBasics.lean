import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

namespace KSOdd

variable {R ι : Type*} [CommRing R]

def Skew (m : ι → ι → R) : Prop :=
  (∀ i, m i i = 0) ∧ (∀ i j, m i j = -m j i)

def RegularModulo (x : ι → R) (J : Ideal R) : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s → ∀ z : R,
    (∃ v : ι → R, z * x i - ∑ j ∈ s, v j * x j ∈ J) →
      ∃ w : ι → R, z - ∑ j ∈ s, w j * x j ∈ J

def cut (x y b : ι → R) : Ideal R :=
  Ideal.span (Set.range fun i => b i * x i + y i)

def One (I : Ideal R) (u : R) : Prop := u - 1 ∈ I

def Adjust [Fintype ι] (x : ι → R) (H : ι → ι → R) (i : ι) : R :=
  1 + ∑ j, H i j * x j

theorem scale {I : Ideal R} {u : R} (h : I ≤ Ring.jacobson R)
    (hu : One I u) : IsUnit u :=
  Ideal.isUnit_of_sub_one_mem_jacobson _ (h hu)

theorem merge {I : Ideal R} {u v : R} (hu : One I u) (hv : One I v) :
    One I (u*v) := by
  unfold One
  rw [show u*v-1 = (u-1)*v + (v-1) by ring]
  exact I.add_mem (I.mul_mem_right _ hu) hv

theorem invert {I : Ideal R} {u v : R} (hu : One I u) (h : u * v = 1) :
    One I v := by
  unfold One
  have hs := I.mul_mem_right v hu
  rw [sub_mul,h,one_mul] at hs
  simpa using I.neg_mem hs

theorem generator (x y b : ι → R) (i : ι) :
    b i*x i+y i ∈ cut x y b :=
  Ideal.subset_span (Set.mem_range_self i)

end KSOdd
