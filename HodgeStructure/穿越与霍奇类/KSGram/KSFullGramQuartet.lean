import KSFullGramReturn

namespace KSGram
open KSFull KSClifford
open scoped Matrix
noncomputable section

structure Quartet (u v w z : V6) : Prop extends Triple u v w where
  fourth : vdot z z = 1
  uz : vdot u z = 0
  vz : vdot v z = 0
  wz : vdot w z = 0

def detector (u v z : V6) := (gap (mixed u v) A).comp (quarter (bridge z))

namespace Quartet
variable {u v w z : V6} (t : Quartet u v w z)
include t

theorem target : detector u v z (zL ℝ) = 8650752 := by
  rw [detector,LinearMap.comp_apply,bridgeZ t.fourth,t.toTriple.toOrtho.gapExact]

theorem shiftedBack {U : Submodule ℝ V6} (a : u ∈ U) (b : v ∈ U) (c : w ∈ U) (d : z ∈ U)
    {X : M ℝ} (h : fixed U X) :
    common3 u v w (realX (bridge z) X) ∧ common3 u v w (imagX (bridge z) X) := by
  have s := h.returnBoth (u:=u) (v:=v) (w:=z) ⟨t.toTriple.toOrtho,t.fourth,t.uz,t.vz⟩ a b d
  have q := antiShift (bridgeTwist t.wz) (h.test c t.three)
  exact ⟨⟨s.1,axisFromTwist s.1.2.2.1 q.1⟩,⟨s.2,axisFromTwist s.2.2.2.1 q.2⟩⟩

theorem vanishes {U : Submodule ℝ V6} (a : u ∈ U) (b : v ∈ U) (c : w ∈ U) (d : z ∈ U)
    {X : M ℝ} (h : fixed U X) : detector u v z (sq4 X) = 0 := by
  obtain ⟨p,q⟩ := t.shiftedBack a b c d h
  rw [detector,LinearMap.comp_apply,shiftReal (bridgeSymmetric _),map_sub,
    t.toTriple.noSquare p,t.toTriple.noSquare q,sub_zero]

theorem exclusion {U : Submodule ℝ V6} (a : u ∈ U) (b : v ∈ U) (c : w ∈ U) (d : z ∈ U) :
    zL ℝ ∉ Submodule.span ℝ {T | ∃ X, fixed U X ∧ T = sq4 X} := by
  have k : Submodule.span ℝ {T | ∃ X, fixed U X ∧ T = sq4 X} ≤
      LinearMap.ker (detector u v z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,h,rfl⟩
    exact t.vanishes a b c d h
  intro e
  have h := LinearMap.mem_ker.mp (k e)
  rw [t.target] at h
  norm_num at h

theorem outside : zL ℝ ∉ Submodule.span ℝ
    {T | ∃ X, fixed (fourSpace u v w z) X ∧ T = sq4 X} := by
  apply t.exclusion
  all_goals apply Submodule.subset_span; simp

end Quartet
end
end KSGram
