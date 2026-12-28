module

public import StructureCompetition.ThreeShared.Individual
public import StructureCompetition.ThreeShared.Compact

/-! Shared approximation with no projection of high coefficients, for any norm on the full output window. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

def Shared (U : Reg) (m : ℕ) := ∃ S, Program initial m S ∧ U ≤ S

/-- One common program at each index, with an independently chosen readout at each target. -/
def Vanishing {d : ℕ} (N : RealNorm (Window d)) (U : Reg) (m : ℕ) : Prop :=
  ∃ S : ℕ → Reg, (∀ n, Program initial m (S n)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ U, N (pack d p) = 1 →
      ∃ q ∈ S n, N (pack d p - pack d q) ≤ ε

/-- Both targets and all actual intermediate results fit the same window. -/
def SharedClosure (U : Reg) (m : ℕ) :=
  ∃ d : ℕ, 2^m ≤ d ∧ bounded U d ∧ ∃ N : RealNorm (Window d), Vanishing N U m

variable {k j d m r : ℕ} {U : Reg}

theorem Shared.vanish (h : Shared U m) (N : RealNorm (Window d)) :
    Vanishing N U m := by
  obtain ⟨S,hs,g⟩ := h
  refine ⟨fun _ => S,fun _ => hs,fun ε he => Eventually.of_forall ?_⟩
  intro n p hp _
  exact ⟨p,g hp,by rw [sub_self,N.map_zero]; exact he.le⟩

theorem Shared.approximate (h : Shared U m) : SharedClosure U m := by
  obtain ⟨S,hs,g⟩ := h
  refine ⟨2^m,le_rfl,fun p hp => program_degree hs p (g hp),RealNorm.ofNormedSpace _,?_⟩
  exact Shared.vanish ⟨S,hs,g⟩ _

theorem padded {S : Reg} (h : Program initial j S) (hle : j ≤ m) : Program initial m S := by
  induction hle with
  | refl => exact h
  | step _ ih => exact program_pad ih

theorem nonempty_family (d m : ℕ) : (family d m).Nonempty :=
  ⟨space d initial,initial,padded Program.start (Nat.zero_le _),rfl⟩

theorem full_target (hd : 2^(6+k) ≤ d) : bounded (tower k) d := by
  intro f hf
  obtain ⟨S,hS,_,g⟩ := individual_tower hf
  exact (program_degree hS _ g).trans hd

theorem adaptive_exact (d k : ℕ) :
    adaptive (space d (tower k)) (family d (6+k)) = 0 := by
  apply adaptive_zero
  intro x
  obtain ⟨p,hp,eq⟩ := Submodule.mem_map.mp x.property
  obtain ⟨S,hS,_,h⟩ := individual_tower hp
  exact ⟨space d S,⟨S,hS,rfl⟩,Submodule.mem_map.mpr ⟨p,h,eq⟩⟩

theorem family_rank {Z : Space (Window d)} (h : Z ∈ grass (family d m)) :
    finrank ℝ Z ≤ m+2 := by
  obtain ⟨Y,⟨S,hs,rfl⟩,he,_⟩ := grass_iff_same_rank.mp h 1 zero_lt_one
  let := program_finite hs
  exact he.ge.trans ((Submodule.finrank_map_le _ _).trans (program_dimension hs))

theorem positive_of_no_flag (hd : 2^m ≤ d) (hu : bounded U d)
    (hh : finrank ℝ U = m+2) (hn : ¬Nonempty (MovingFlag m U)) :
    0 < width (space d U) (family d m) 1 := by
  apply lt_of_le_of_ne (width_nonneg _ _ _)
  intro hz
  obtain ⟨Z,hZ,h⟩ := (width_zero_iff _ (nonempty_family _ _) one_pos).mp hz.symm
  have hr : finrank ℝ (space d U) = m+2 := (space_rank hu).trans hh
  have eq := eq_of_le_of_finrank_le h ((family_rank hZ).trans_eq hr.symm)
  rw [← eq] at hZ
  exact hn (extract_flag hd hu hh hZ)

theorem Vanishing.mono {N : RealNorm (Window d)} (h : Vanishing N U j)
    (hle : j ≤ m) : Vanishing N U m := by
  obtain ⟨S,g,hS⟩ := h
  exact ⟨S,fun n => padded (g n) hle,hS⟩

theorem Vanishing.not_pos {N : RealNorm (Window d)} (h : Vanishing N U m) :
    ¬ 0 < normWidth N (space d U) (family d m) 1 := by
  intro hpos
  let w := normWidth N (space d U) (family d m) 1
  change 0 < w at hpos
  obtain ⟨S,g,hS⟩ := h
  obtain ⟨n,hn⟩ := (hS (w/2) (half_pos hpos)).exists
  have ok : feasible N (space d U) (family d m) 1 (w/2) := by
    refine ⟨(half_pos hpos).le,fun _ => ⟨space d (S n),S n,g n,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩ hnorm
    obtain ⟨q,hq,hl⟩ := hn p hp hnorm
    exact ⟨0,_,Submodule.mem_map.mpr ⟨q,hq,rfl⟩,hl⟩
  exact (half_lt_self hpos).not_ge (normWidth_le ok)

theorem too_small (hu : bounded U d) (hr : m+2 < finrank ℝ U) :
    0 < width (space d U) (family d m) 1 := by
  apply lt_of_le_of_ne (width_nonneg _ _ _)
  intro hz
  obtain ⟨Z,hZ,h⟩ := (width_zero_iff _ (nonempty_family _ _) one_pos).mp hz.symm
  have hle := (Submodule.finrank_mono h).trans (family_rank hZ)
  rw [space_rank hu] at hle
  exact hr.not_ge hle

theorem closure_lower (hr : finrank ℝ U = m+2) (hn : ¬Nonempty (MovingFlag m U))
    (hit : SharedClosure U r) : m+1 ≤ r := by
  obtain ⟨d,hd,hb,N,hN⟩ := hit
  by_contra! hl
  have h : 0 < width (space d U) (family d r) 1 := by
    by_cases he : r = m
    · subst r; exact positive_of_no_flag hd hb hr hn
    exact too_small hb (by omega)
  exact hN.not_pos (normWidth_pos N (nonempty_family _ _) h one_pos)

theorem minima_of_no_flag (hr : finrank ℝ U = m+2) (hn : ¬Nonempty (MovingFlag m U))
    (upper : Shared U (m+1)) :
    IsLeast {r | SharedClosure U r} (m+1) ∧ IsLeast {r | Shared U r} (m+1) :=
  ⟨⟨upper.approximate,fun _ h => closure_lower hr hn h⟩,
    ⟨upper,fun _ h => closure_lower hr hn (Shared.approximate h)⟩⟩

end
end StructureCompetition.ThreeShared
