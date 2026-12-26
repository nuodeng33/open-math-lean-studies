module

public import RankCompetition.TR05.FanZero
public import RankCompetition.TR05.FanKernel

/-!
Extend a fixed independent list of radial slots to all labels using
points that are killed by the same projection. Only ordinary labels
are varied at this stage.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable (C : Chart K Q) (H : Labels I)

def IndependentOn (s : Finset I) (x : X I K) : Prop :=
  ∀ u : I → ℝ, (∑ i ∈ s, u i • ray C H x i) = 0 → ∀ i ∈ s, u i = 0

variable {C H} {s : Finset I} {x : X I K}

lemma rays_eq {z : X I K} (ha : H.a ∈ s) (hb : H.b ∈ s)
    (hz : ∀ i ∈ s, z i = x i) (i) (hi : i ∈ s) :
    ray C H z i = ray C H x i := by simp only [ray,hz _ hi,hz _ ha,hz _ hb]

theorem IndependentOn.extend {i : I} (ha : H.a ∈ s) (hb : H.b ∈ s)
    (h : IndependentOn C H s x) (hi : i ∉ s)
    {v : K → ℝ} (hv : C.val v ∉ Submodule.span ℝ (ray C H x '' (s : Set I))) :
    IndependentOn C H (insert i s) (Function.update x i v) := by
  let y := Function.update x i v
  have he (j) (hj : j ∈ s) : y j = x j := by
    simp [y,ne_of_mem_of_not_mem hj hi]
  have hy : ray C H y i = C.val v := by
    simp [ray,y,ne_of_mem_of_not_mem ha hi |>.symm,ne_of_mem_of_not_mem hb hi |>.symm]
  intro u hu
  have ht (j) (hj : j ∈ s) : u j • ray C H y j = u j • ray C H x j :=
    congrArg (u j • ·) (rays_eq ha hb he j hj)
  rw [sum_insert hi,hy,sum_congr rfl ht] at hu
  have hz : u i = 0 := by
    by_contra hne
    apply hv
    apply (Submodule.smul_mem_iff _ hne).mp
    rw [eq_neg_of_add_eq_zero_left hu]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hj,rfl⟩))
  rw [hz,zero_smul,zero_add] at hu
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact hz
  exact h u hu j hj

end RankCompetition.TR05.Fan
