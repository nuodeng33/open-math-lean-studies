module

public import LogRank.SquarePivot

/-!
Perturb the hyperplane while fixing the ambient generating
space. The distinguished square remains outside for all small
parameters, by maximality at the starting hyperplane.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Filter Topology Submodule
variable {X : Type} [Fintype X] {P V L : Space X} {u : X → ℝ}

def tilt (u : X → ℝ) (l : (X → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  (1+t*l u) • LinearMap.id - t • (l.smulRight u)

omit [Fintype X] in
theorem tilt_apply (u : X → ℝ) (l : (X → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) (v : X → ℝ) :
    tilt u l t v = (1+t*l u) • v - (t*l v) • u := by
  simp only [tilt,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,smul_smul]

omit [Fintype X] in
theorem tilt_moves (P : Space X) (u : X → ℝ) (l : (X → ℝ) →ₗ[ℝ] ℝ) :
    Lifts P (fun t => P.map (tilt u l t)) := by
  intro p hp
  refine ⟨fun t => tilt u l t p,?_,by simp [tilt_apply],fun _ => ⟨p,hp,rfl⟩⟩
  simp only [tilt_apply]
  fun_prop

omit [Fintype X] in
theorem tilt_preserves (P : Space X) (u : X → ℝ) (l : (X → ℝ) →ₗ[ℝ] ℝ)
    {t : ℝ} (ht : 1+t*l u ≠ 0) : P.map (tilt u l t) ⊔ line u = P ⊔ line u := by
  have hu : u ∈ line u := mem_span_singleton_self _
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rintro _ ⟨p,hp,rfl⟩
    rw [tilt_apply]
    exact Submodule.sub_mem _ ((le_sup_left : P ≤ P ⊔ line u) (P.smul_mem _ hp))
      ((le_sup_right : line u ≤ P ⊔ line u) ((line u).smul_mem _ hu))
  apply sup_le _ le_sup_right
  intro p hp
  apply (Submodule.smul_mem_iff _ ht).mp
  have hh : tilt u l t p ∈ P.map (tilt u l t) := ⟨p,hp,rfl⟩
  refine mem_sup.mpr ⟨_,hh,_,(line u).smul_mem (t*l p) hu,?_⟩
  rw [tilt_apply,sub_add_cancel]

theorem Pivot.tilt_out (h : Pivot L V P u) (l : (X → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, u^2 ∉ level L V (P.map (tilt u l t)) := by
  obtain ⟨hp,hu,_,hs,hm⟩ := h
  have hh := (Lifts.fixed L).join ((tilt_moves P u l).product (Lifts.fixed V))
  apply hh.outside hs
  have hc : Continuous (fun t : ℝ => 1+t*l u) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 1+t*l u ≠ 0 :=
    (hc.tendsto 0).eventually (isOpen_ne.mem_nhds (by simp))
  filter_upwards [hn] with t ht
  have he := tilt_preserves P u l ht
  exact hm _ (le_sup_left.trans (he.le.trans (extend_le hp hu)))
    (finrank_map_le _ _) he

omit [Fintype X] in
/-- The new coordinate of p + c u in the moving presentation
is c + t l(p + c u) after scaling by 1 + t l(u). -/
theorem new_coordinate (u p : X → ℝ) (c : ℝ) (l : (X → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) :
    (1+t*l u) • (p+c • u) =
      tilt u l t p + (c+t*l (p+c • u)) • u := by
  rw [tilt_apply,map_add,map_smul]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

end LogRank.Paired
