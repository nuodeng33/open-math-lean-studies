import ProfilesSection
import Mathlib.Topology.Instances.Real.Lemmas

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type}
variable {S : U → Set I} {u : U} {z : I → ℝ}

def unit (i : I) : I → ℝ := fun j => if j=i then 1 else 0

def point (S : U → Set I) (u : U) (z : I → ℝ) (t : ℝ) : Data S :=
  ⟨(u,fun i => if i ∈ S u then (1-t)*z i + t else 0),by
    intro i hi
    exact ite_eq_right hi⟩

theorem one_point (S : U → Set I) (u : U) (z : I → ℝ) :
    point S u z 1 = point S u 0 1 := by
  apply Subtype.ext
  simp [point]

theorem zero_point (h : legal (S u) z) : out S (point S u z 0) = z := by
  funext i
  by_cases v : i ∈ S u
  · simp [out,point,v]
  · simp [out,point,v,h i v]

theorem positive_point (S : U → Set I) (u : U) (nz : ∀ i, 0 ≤ z i)
    {t : ℝ} (h : t ∈ Set.Ioc (0:ℝ) 1) : live (S u) (out S (point S u z t)) := by
  intro i hi
  have r : 0 < (1-t)*z i+t :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) (nz i)) h.1
  simpa only [out,point,ite_eq_left hi] using r.ne'

end Profiles
