import StructureCompetition.StableCore.CoreEquivalence
import PeriodBetti

/-! Comparing moving outputs at the same time by ordinary metric distance. -/

open StructureCompetition Set Topology
noncomputable section
namespace PeriodMenu

variable {J H : Type} [NormedAddCommGroup H]

abbrev Data (J H : Type) := unitInterval × (J → H)

def frame (a : J → unitInterval → H) (t : unitInterval) (y : H) : Data J H :=
  (t, fun j => y - a j t)

def out (a : J → unitInterval → H) (p : J × unitInterval) : Data J H :=
  frame a p.2 (a p.1 p.2)

def rows (a : J → unitInterval → H) (j : J) : Set (Data J H) :=
  range fun t => frame a t (a j t)

def test (a : J → unitInterval → H) (z : unitInterval → H) : Set (Data J H) :=
  range fun t => frame a t (z t)

def slice (j : J) : Set (J × unitInterval) :=
  range fun t => (j,t)

theorem slice_output (a : J → unitInterval → H) (j : J) :
    out a '' slice j = rows a j := by
  rw [slice, ← range_comp]
  rfl

theorem test_nonempty (a : J → unitInterval → H) (z : unitInterval → H) :
    (test a z).Nonempty := range_nonempty _

theorem rows_nonempty (a : J → unitInterval → H) (j : J) :
    (rows a j).Nonempty := range_nonempty _

theorem cont_frame (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (z : unitInterval → H) (hz : Continuous z) :
    Continuous fun t => frame a t (z t) :=
  continuous_id.prodMk (continuous_pi fun j => hz.sub (ha j))

theorem test_compact (a : J → unitInterval → H) (ha : ∀ j, Continuous (a j))
    (z : unitInterval → H) (hz : Continuous z) :
    IsCompact (test a z) := isCompact_range (cont_frame a ha z hz)

theorem out_injective (a : J → unitInterval → H)
    (sep : ∀ t, Function.Injective fun j => a j t) :
    Function.Injective (out a) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ h
  have e : t = u := congrArg Prod.fst h
  subst u
  have h' : a j t - a j t = a k t - a j t :=
    congrFun (congrArg Prod.snd h) j
  exact Prod.ext (sep t (sub_left_injective h')) rfl

section Metric
variable [Fintype J]

theorem same_time (a : J → unitInterval → H) (j : J)
    (t : unitInterval) (y : H) :
    dist (frame a t y) (frame a t (a j t)) ≤ dist y (a j t) := by
  rw [Prod.dist_eq]
  refine max_le (by simpa only [frame,dist_self] using (dist_nonneg (x := y) (y := a j t))) ?_
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
  intro k
  change ‖(y - a k t) - (a j t - a k t)‖ ≤ _
  rw [← dist_eq_norm, dist_sub_right]

theorem dislocated (a : J → unitInterval → H) (j : J)
    (t s : unitInterval) (y : H) :
    dist y (a j t) ≤ dist (frame a t y) (frame a s (a j s)) := by
  rw [Prod.dist_eq]
  apply le_trans _ (le_max_right _ _)
  have h := dist_le_pi_dist (frame a t y).2 (frame a s (a j s)).2 j
  change dist (y - a j t) (a j s - a j s) ≤ _ at h
  rw [sub_self, dist_zero_right, ← dist_eq_norm] at h
  exact h

theorem row_distance (a : J → unitInterval → H) (j : J)
    (t : unitInterval) (y : H) :
    strategyErr (rows a) j (frame a t y) = dist y (a j t) := by
  rw [strategyErr_eq_infDist_S]
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem
      (show frame a t (a j t) ∈ rows a j from ⟨t,rfl⟩)).trans (same_time a j t y)
  · apply (Metric.le_infDist (rows_nonempty a j)).mpr
    rintro _ ⟨s,rfl⟩
    exact dislocated a j t s y

end Metric
end PeriodMenu
