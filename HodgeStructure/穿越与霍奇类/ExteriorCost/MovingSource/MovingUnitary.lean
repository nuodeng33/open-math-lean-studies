import MovingRays

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

variable [DecidableEq N]

omit [Fintype I] in
theorem unit_inj {g : Blocks I N} (hg : star g*g=1) :
    Function.Injective (turn g) := by
  intro x y h
  change g*x=g*y at h
  have hh := congrArg (fun z => star g*z) h
  simpa only [← mul_assoc,hg,one_mul] using hh

theorem both_unit {g : Blocks I N} (hg : star g*g=1) :
    g*star g=1 := by
  obtain ⟨k,hk,_⟩ := turn_regular (unit_inj hg)
  have he : star g=k := by
    calc
      star g=star g*(g*k) := by rw [hk,mul_one]
      _=k := by rw [←mul_assoc,hg,one_mul]
  rw [he,hk]

variable {J : Type*} [Fintype J]

theorem unit_peak (D : J → Submodule ℂ (Blocks I N)) :
    ∃ g : Blocks I N, star g*g=1 ∧
      ∀ j (x : D j), test g x=0 → ∀ h,
             test h (turn g x) ∈ ((test g).domRestrict (D j)).range := by
  classical
  obtain ⟨g,hg,best⟩ := score_best D test (fun g => star g*g=1) (p:=1) (by simp)
  refine ⟨g,hg,?_⟩
  intro j x hx h
  let R := ((test g).domRestrict (D j)).range
  let S := R.comap (test.flip (turn g x))
  apply ray_span S _ h
  intro i u
  change test (ray i u u) (turn g x) ∈ R
  rw [← test_mul]
  by_contra hr
  have hit := score_jump D (test g) (test (ray i u u*g)) (j:=j) (x:=x) hx hr
  obtain ⟨t,ht,he⟩ := circle_meet hit (lengthSq u) (real_sq u)
  have hs := best _ (twist g hg i u t he)
  rw [map_add,map_smul] at hs
  exact ht.not_ge hs

end MovingSource
