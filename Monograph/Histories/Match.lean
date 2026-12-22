module

public import Histories.Normalize
public import Histories.Programs

/-! The actual output set of each of the three surviving histories equals the corresponding full wire image on the exact-degree locus. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32 Classify32
noncomputable section


variable {p : Poly}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 10000 in
theorem to_wire {s : Shape} (pr : Reaches (inputs ℝ) (labels s) p) :
    ∃ z : Fin 35 → ℝ, p = wire s (fun i => C (z i)) X := by
  cases s with
  | square16 =>
    obtain ⟨b₁,b₂,c₁,c₂,d₁,d₂,base⟩ :=
      stage_twelve (h:=[(4,12),(16,16)]) pr
    obtain ⟨e₁,e₂,step⟩ := base.step (by decide) 3 5 rfl rfl
    obtain ⟨f₁,f₂,last⟩ := step.step (by decide) 6 6 rfl rfl
    obtain ⟨r,z,eq⟩ := last.output
    exact ⟨![b₁ 0,b₂ 0,c₁ 1,c₁ 0,c₂ 1,c₂ 0,d₁ 1,d₁ 0,d₂ 2,d₂ 1,d₂ 0,
      e₁ 1,e₁ 0,e₂ 3,e₂ 2,e₂ 1,e₂ 0,f₁ 4,f₁ 3,f₁ 2,f₁ 1,f₁ 0,
      f₂ 4,f₂ 3,f₂ 2,f₂ 1,f₂ 0,r,z 6,z 5,z 4,z 3,z 2,z 1,z 0],eq⟩
  | product20 =>
    obtain ⟨b₁,b₂,c₁,c₂,d₁,d₂,base⟩ :=
      stage_twelve (h:=[(8,12),(12,20)]) pr
    obtain ⟨e₁,e₂,step⟩ := base.step (by decide) 4 5 rfl rfl
    obtain ⟨f₁,f₂,last⟩ := step.step (by decide) 5 6 rfl rfl
    obtain ⟨r,z,eq⟩ := last.output
    exact ⟨![b₁ 0,b₂ 0,c₁ 1,c₁ 0,c₂ 1,c₂ 0,d₁ 1,d₁ 0,d₂ 2,d₂ 1,d₂ 0,
      e₁ 2,e₁ 1,e₁ 0,e₂ 3,e₂ 2,e₂ 1,e₂ 0,f₁ 3,f₁ 2,f₁ 1,f₁ 0,
      f₂ 4,f₂ 3,f₂ 2,f₂ 1,f₂ 0,r,z 6,z 5,z 4,z 3,z 2,z 1,z 0],eq⟩
  | product24 =>
    obtain ⟨b₁,b₂,c₁,c₂,d₁,d₂,base⟩ :=
      stage_twelve (h:=[(12,12),(8,24)]) pr
    obtain ⟨e₁,e₂,step⟩ := base.step (by decide) 5 5 rfl rfl
    obtain ⟨f₁,f₂,last⟩ := step.step (by decide) 4 6 rfl rfl
    obtain ⟨r,z,eq⟩ := last.output
    exact ⟨![b₁ 0,b₂ 0,c₁ 1,c₁ 0,c₂ 1,c₂ 0,d₁ 1,d₁ 0,d₂ 2,d₂ 1,d₂ 0,
      e₁ 3,e₁ 2,e₁ 1,e₁ 0,e₂ 3,e₂ 2,e₂ 1,e₂ 0,f₁ 2,f₁ 1,f₁ 0,
      f₂ 4,f₂ 3,f₂ 2,f₂ 1,f₂ 0,r,z 6,z 5,z 4,z 3,z 2,z 1,z 0],eq⟩

theorem reaches_wire_iff (s : Shape) :
    Reaches (inputs ℝ) (labels s) p ↔
      ∃ z : Fin 35 → ℝ, p = wire s (fun i => C (z i)) X :=
  ⟨to_wire,by rintro ⟨z,rfl⟩; exact wire_labelled s z⟩

def exactWireImage (s : Shape) : Set Vec :=
  {v | v (Fin.last 32) ≠ 0 ∧ ∃ z : Fin 35 → ℝ,
    ∀ i : Fin 33, v i=(wire s (fun j => C (z j)) X).coeff i}

theorem image_eq_wire (s : Shape) : image (labels s) = exactWireImage s := by
  ext v
  constructor
  · rintro ⟨p,⟨pr,deg⟩,rfl⟩
    have nz : p ≠ 0 := fun e => by rw [e,natDegree_zero] at deg; omega
    have hlead : vector p (Fin.last 32) ≠ 0 := by
      change p.coeff 32 ≠ 0
      rw [←deg,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr nz
    obtain ⟨z,e⟩ := to_wire pr
    exact ⟨hlead,z,fun i => by rw [vector,e]⟩
  · rintro ⟨lead,z,co⟩
    let q := wire s (fun j => C (z j)) (X : Poly)
    have nz : q.coeff 32≠0 := (co (Fin.last 32)) ▸ lead
    exact ⟨q,⟨wire_labelled s z,le_antisymm (wire_degree s z) (le_natDegree_of_ne_zero nz)⟩,
      (funext co).symm⟩

theorem main_images : (⋃ s : Shape, programImage (labels s)) = dominantOutputs := by
  simp_rw [programImage_eq,image_eq_wire]
  ext v
  simp only [Set.mem_iUnion,exactWireImage,dominantOutputs,Set.mem_ofPred_eq]
  exact exists_and_left

/-- The two pieces are not asserted to be disjoint. -/
theorem labelled_output_decomposition :
    Upper.coefficientOutputs 32 = dominantOutputs ∪ outputs Excluded := by
  rw [←main_images]
  simp_rw [programImage_eq]
  ext v
  rw [output_iff]
  constructor
  · rintro ⟨h,len,hv⟩
    by_cases good : h ∈ mainLabels
    · obtain ⟨s,rfl⟩ := mainLabels_iff.mp good
      exact .inl (Set.mem_iUnion.mpr ⟨s,hv⟩)
    · obtain ⟨p,hp,rfl⟩ := hv
      exact .inr ⟨p,⟨h,len,good,hp⟩,rfl⟩
  · rintro (inMain|⟨p,⟨h,len,_,hp⟩,rfl⟩)
    · obtain ⟨s,hv⟩ := Set.mem_iUnion.mp inMain
      exact ⟨labels s,by cases s <;> decide,hv⟩
    · exact ⟨h,len,p,hp,rfl⟩

end
end MultiplicationBudget.Histories
