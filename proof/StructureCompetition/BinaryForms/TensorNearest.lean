module

public import StructureCompetition.BinaryForms.Frobenius

/-! Closest points of the full symmetric rank-one cone, with Frobenius distances on all array entries. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {A B : ArrayTensor d}

def NearestTensor (d : ℕ) (A B : ArrayTensor d) :=
  Pure d B ∧ ∀ U, Pure d U → frobSq (A-B)≤frobSq (A-U)

def errorTensor (A : ArrayTensor d) :=
  sInf ((fun U => frobSq (A-U)) '' {U | Pure d U})

theorem tensor_nearest (hp : Form d Q) :
    NearestTensor d (tensor d P) (tensor d Q) ↔ Nearest d P Q := by
  constructor
  · rintro ⟨hq,h⟩
    refine ⟨(tensor_pure hp).mp hq,fun U hu => ?_⟩
    simpa only [tensor_distance] using h _ hu.tensor
  rintro ⟨hq,h⟩
  refine ⟨hq.tensor,fun U hu => ?_⟩
  obtain ⟨R,hr,rfl⟩ := hu.preimage
  rw [tensor_distance,tensor_distance]
  exact h R hr

theorem tensor_minimum (d : ℕ) (P : ℝ[X]) :
    IsLeast ((fun U => frobSq (tensor d P-U)) '' {U | Pure d U}) (errorSq d P) := by
  obtain ⟨Q,hq,he⟩ := (error_minimum d P).1
  refine ⟨⟨tensor d Q,RankOne.tensor hq,(tensor_distance d P Q).trans he⟩,?_⟩
  rintro _ ⟨U,hu,rfl⟩
  obtain ⟨R,hr,rfl⟩ := Pure.preimage hu
  dsimp only
  rw [tensor_distance]
  exact cone_bound _ _ hr

theorem tensor_error (d : ℕ) (P : ℝ[X]) :
    errorTensor (tensor d P)=errorSq d P := (tensor_minimum d P).csInf_eq

theorem nearest_image (d : ℕ) (P : ℝ[X]) :
    Set.BijOn (tensor d) (closest d P) {B | NearestTensor d (tensor d P) B} := by
  refine ⟨fun _ h => (tensor_nearest (RankOne.form h.1)).mpr h,
    fun _ hu _ hv => (tensor_bijective d).injOn (RankOne.form hu.1) (RankOne.form hv.1),
    fun U hu => ?_⟩
  obtain ⟨Q,hq,rfl⟩ := Pure.preimage hu.1
  exact ⟨Q,(tensor_nearest hq.form).mp hu,rfl⟩

theorem harmonic_tensors (hd : 3≤d) (hp : Form d P) (hn : P≠0)
    (hh : Harmonic d ((spectral d P)⁻¹ • P)) :
    {B | NearestTensor d (tensor d P) B}.ncard=d ∧ ∃ a : ℝ,
      Set.BijOn (tensor d ∘ projection d P) {t ∈ period | ∃ j : ℤ, (j:ℝ)*π=a+d*t}
        {B | NearestTensor d (tensor d P) B} := by
  obtain ⟨hc,a,h⟩ := harmonic_closest hd hp hn hh
  exact ⟨(nearest_image d P).ncard_eq.symm.trans hc,a,(nearest_image d P).comp h⟩

theorem radial_tensors (hd : 0<d) (hp : Form d P) (hn : P≠0)
    (hr : RadialPoint d ((spectral d P)⁻¹ • P)) :
    Set.BijOn (tensor d ∘ projection d P) period {B | NearestTensor d (tensor d P) B} :=
  (nearest_image d P).comp (radial_closest hd hp hn hr).1

end
end StructureCompetition.BinaryForms
