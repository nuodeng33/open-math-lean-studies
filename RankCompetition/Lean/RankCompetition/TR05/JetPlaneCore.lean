module

public import RankCompetition.TR05.JetPlaneCell

/-!
Distinct slopes in the two rows detect each angular variation on the active rectangle.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

namespace Coordinates
variable (G : Coordinates A B I)

theorem slopes {i j : I} (hne : i ≠ j) {u v : ℝ}
    (hz : ∀ k, G.coeff i k * u + G.coeff j k * v = 0) :
    u = 0 ∧ v = 0 := by
  have h := hz false
  have h' := hz true
  simp [coeff] at h h'
  have hh : (G.slope i-G.slope j) * u = 0 := by
    linear_combination h' - G.slope j * h
  have hu := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (G.slope.injective.ne hne))
  exact ⟨hu,by linarith⟩

theorem recover [Fintype I] (v : I → Point A B) (w : I → Bool → ℝ)
    (hg : ∀ i, G.pivots i (v i) = 0)
    (h : ∀ k a b, G.inside v w k a b = 0) : v = 0 ∧ w = 0 := by
  have hx (i) : (v i).1 (G.x i) = 0 := congrArg Prod.fst (hg i)
  have hy (i) : (v i).2 (G.y i) = 0 := congrArg Prod.snd (hg i)
  have hw : w = 0 := by
    funext i k
    have hh := h k (G.x i) (G.y i)
    rw [core,hx,hy] at hh
    simpa using hh
  have hs (i j : I) (hne : j ≠ i) : (v j).1 (G.x i) = 0 ∧ (v i).2 (G.y j) = 0 := by
    apply G.slopes hne
    intro k
    have hh := h k (G.x i) (G.y j)
    simpa only [core,hw,Pi.zero_apply,zero_mul,zero_add] using hh
  refine ⟨?_,hw⟩
  funext i
  apply Prod.ext
  · funext a
    by_cases ha : G.vacantX a
    · have hh := h false a (G.y i)
      rw [strip_y _ _ _ _ _ ha] at hh
      simpa [coeff] using hh
    unfold vacantX at ha
    push Not at ha
    obtain ⟨j,rfl⟩ := ha
    by_cases hi : i = j
    · subst j; exact hx i
    exact (hs j i hi).1
  funext b
  by_cases hb : G.vacantY b
  · have hh := h false (G.x i) b
    rw [strip_x _ _ _ _ _ hb] at hh
    simpa [coeff] using hh
  unfold vacantY at hb
  push Not at hb
  obtain ⟨j,rfl⟩ := hb
  by_cases hi : j = i
  · subst j; exact hy i
  exact (hs i j hi).2

end Coordinates

end Plane

end RankCompetition.TR05.Jet
