module

public import StructureCompetition.ThreeShared.FiniteFlag

/-! Finite-list error and both shared costs in any full coefficient norm. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

/-- The unit sphere and the approximation error use the same arbitrary norm. -/
def MenuGap (m : ℕ) (U : Reg) : Prop :=
  ∀ d : ℕ, 2^m ≤ d → bounded U d → ∀ N : RealNorm (Window d), ∀ j : ℕ, 0 < j →
    0 < normWidth N (space d U) (family d m) j

structure CommonCosts (m : ℕ) (U : Reg) : Prop where
  dim : finrank ℝ U = m+2
  exact : IsLeast {r | Shared U r} (m+1)
  closure : IsLeast {r | SharedClosure U r} (m+1)
  positive : MenuGap m U

theorem common_of_no_flag {m : ℕ} {U : Reg} (hd : finrank ℝ U = m+2)
    (h : ¬Nonempty (MovingFlag m U)) (hu : Shared U (m+1)) :
    CommonCosts m U := by
  obtain ⟨hcl,hex⟩ := minima_of_no_flag hd h hu
  exact ⟨hd,hex,hcl,fun d hmd hb norm _ hj =>
    normWidth_pos norm (nonempty_family _ _) (positive_of_no_flag hmd hb hd h) hj⟩

theorem CommonCosts.uniform {m : ℕ} {U : Reg} (h : CommonCosts m U)
    {d : ℕ} (hd : 2^m ≤ d) (hb : bounded U d)
    (N : RealNorm (Window d)) {j : ℕ} (hj : 0 < j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Fin j → Reg, (∀ i, Program initial m (S i)) →
      ∃ p ∈ U, N (pack d p) = 1 ∧
        ∀ i, ∀ q ∈ S i, ε < N (pack d p - pack d q) := by
  let w := normWidth N (space d U) (family d m) j
  have hw : 0 < w := h.positive d hd hb N j hj
  refine ⟨w/2,half_pos hw,?_⟩
  intro S hs
  by_contra! hbad
  apply (half_lt_self hw).not_ge
  apply normWidth_le (N:=N) (W:=space d U) (A:=family d m) (k:=j)
  refine ⟨(half_pos hw).le,fun i => ⟨_,S i,hs i,rfl⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩ hn
  obtain ⟨i,q,hq,hsmall⟩ := hbad p hp hn
  exact ⟨i,_,Submodule.mem_map.mpr ⟨q,hq,rfl⟩,hsmall⟩

/-- A single target may choose its program. -/
theorem adaptive_any_norm {m : ℕ} (hm : 6 ≤ m)
    {d : ℕ} (N : RealNorm (Window d)) (p : ℝ[X]) (hp : p ∈ targets m) :
    ∃ S, Program initial m S ∧ ∃ q ∈ S, N (pack d p - pack d q) = 0 := by
  obtain ⟨S,hs,_,hx⟩ := individual hm p hp
  exact ⟨S,hs,p,hx,by rw [sub_self,N.map_zero]⟩

theorem tower_no_flag {m : ℕ} (hm : 6 ≤ m)
    (h : ¬Nonempty (MovingFlag m (targets m))) :
    CommonCosts m (targets m) :=
  common_of_no_flag (dim_targets hm) h (joint hm)

end

end StructureCompetition.ThreeShared
