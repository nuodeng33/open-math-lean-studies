import MovingMeet

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix

abbrev TwoMore (B : Type*) := Option (Option B)
abbrev Square (B : Type*) := Matrix B B ℂ

def skip {B : Type*} :
    Matrix B (TwoMore B) ℂ →ₗ[ℂ] Square (TwoMore B) :=
  { toFun u := Matrix.of fun a b =>
      match a with
      | none => 0
      | some none => 0
      | some (some c) => u c b
    map_add' u v := by
      ext a b
      rcases a with _|(_|_)
      all_goals simp
    map_smul' c u := by
      ext a b
      rcases a with _|(_|_)
      all_goals simp }

theorem skip_free {B : Type*} : Function.Injective (skip (B:=B)) := by
  intro x y h
  ext i j
  exact congrArg (fun M => M (some (some i)) j) h

variable {B : Type*} [Fintype B]

theorem skip_cost (B : Type*) [Fintype B] :
    finrank ℂ (skip (B:=B)).range + 1=(Fintype.card (TwoMore B)-1)^2 := by
  rw [LinearMap.finrank_range_of_inj skip_free,finrank_matrix]
  simp [TwoMore]
  ring

theorem first_two {x : Square (TwoMore B)} (hx : x∈skip.range)
    (K : Square (TwoMore B)) :
    (x*K) none (some none)=0 ∧ (x*K) (some none) none=0 := by
  obtain ⟨u,rfl⟩ := hx
  simp [Matrix.mul_apply,skip]

theorem cross_equal {g h k s x : Square (TwoMore B)} [DecidableEq B]
    (hs : sᵀ=s) (hk : h*k=1) (hx : x∈skip.range) :
    ((x+g*s*h)*(k*gᵀ)) none (some none)=((x+g*s*h)*(k*gᵀ)) (some none) none := by
  obtain ⟨ha,hb⟩ := first_two hx (k*gᵀ)
  have ht : (g*s*gᵀ)ᵀ=g*s*gᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,hs,mul_assoc]
  rw [add_mul,Matrix.add_apply,Matrix.add_apply,ha,hb,←mul_assoc,mul_assoc (g*s),hk,mul_one]
  exact congrArg (fun z => 0+z (some none) none) ht

theorem sharp [DecidableEq B] :
    ∃ U : Submodule ℂ (Square (TwoMore B)),
      finrank ℂ U + 1=(Fintype.card (TwoMore B)-1)^2 ∧
      ∀ g h k l : Square (TwoMore B), g*l=1 → h*k=1 →
       ∃ z, ¬∃ x ∈ U, ∃ s : Square (TwoMore B), sᵀ=s ∧ z=x+g*s*h := by
  refine ⟨skip.range,skip_cost B,?_⟩
  intro g h k l hg hk
  let X : Square (TwoMore B) := Matrix.single none (some none) 1
  refine ⟨X*(lᵀ*h),?_⟩
  rintro ⟨x,hx,s,hs,he⟩
  have E := cross_equal (g:=g) hs hk hx
  have eq : X*(lᵀ*h)*(k*gᵀ)=X := by
    rw [mul_assoc X,←mul_assoc (lᵀ*h),mul_assoc (lᵀ) h k,hk,mul_one,
      ←Matrix.transpose_mul,hg,Matrix.transpose_one,mul_one]
  rw [←he,eq] at E
  simp [X] at E

end MovingSource
