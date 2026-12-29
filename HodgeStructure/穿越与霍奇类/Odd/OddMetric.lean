import OddNoLabel
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace OddCube
variable {d n : ℕ}

def surface (d : ℕ) := Metric.sphere (0 : Cube d) 1

theorem surface_iff {x : Cube d} :
    x ∈ surface d ↔ Shell (d-1) x := by
  change dist x 0 = 1 ↔ _
  rw [dist_pi_eq_iff (by exact zero_lt_one)]
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero, Shell]
  exact ⟨fun h => ⟨h.2,h.1,fun j hj => by omega⟩, fun h => ⟨h.2.1,h.1⟩⟩

theorem surface_ne (n : ℕ) : (surface (n+1)).Nonempty := by
  refine ⟨pole 0,surface_iff.mpr ?_⟩
  have p := (firstPole (n:=n) zero_lt_one).1 _ (List.mem_singleton_self _)
  exact ⟨p.1,p.2.1,fun i hi => by omega⟩

def axes (n : ℕ) (v : Cube (n+1)) : Fin (n+1) :=
  Classical.choose (Finset.exists_max_image Finset.univ v Finset.univ_nonempty)

def best (v : Cube (n+1)) := axes n (fun i => |v i|)

theorem large {x : Cube (n+1)} (h : x ≠ 0) :
    |x (best x)| = dist x 0 := by
  obtain ⟨⟨i,hi⟩,hc⟩ := (dist_pi_eq_iff (dist_pos.mpr h)).mp rfl
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero] at hi hc
  refine le_antisymm (hc _) ?_
  rw [←hi]
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun j => |x j|) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def sig (v : Cube (n+1)) : Mark (n+1) := (best v,decide (0 < v (best v)))

theorem rev {v : Cube (n+1)} (hv : v ≠ 0) :
    sig (-v) = swap (sig v) := by
  have hb : best (-v) = best v := by simp [best]
  have hp : 0 < |v (best v)| := by rw [large hv]; exact dist_pos.mpr hv
  have hn := abs_pos.mp hp
  simp only [sig,swap,hb,Pi.neg_apply,neg_pos]
  rcases hn.lt_or_gt with g|g
  · simp [g,g.not_gt]
  · simp [g,g.not_gt]

theorem closeSign {x y : Cube (n+1)} (hx : x ≠ 0) (h : dist x y < dist x 0)
    (e : (sig x).1 = (sig y).1) : (sig x).2 = (sig y).2 := by
  change best x = best y at e
  have ht := (dist_le_pi_dist x y (best x)).trans_lt h
  rw [← large hx, Real.dist_eq] at ht
  simp only [sig,←e]
  have h' : 0 < x (best x) ↔ 0 < y (best x) := by
    rcases le_total (x (best x)) 0 with g|g
    · rw [abs_of_nonpos g] at ht
      constructor <;> intro <;> linarith [abs_lt.mp ht]
    · rw [abs_of_nonneg g] at ht
      constructor <;> intro <;> linarith [abs_lt.mp ht]
  simp [h']

end OddCube
