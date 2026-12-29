module

public import RankCompetition.TR05.JetClusterMidEvenItem

/-! The destinations and lengths meet the conditions on individual blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

theorem check (e : Labels A s k) (he : 0 < (G.batches e).count) :
    0 < (G.batches e).n ∧
    size q s (G.batches e).src + 1 ≤
      2*q-size q s (G.f (G.batches e).src)+(G.batches e).n ∧
    (1 < (G.batches e).n →
      (G.batches e).dst ≠ (G.batches e).src ∧
      (G.batches e).dst ≠ G.f (G.batches e).src ∧
      (G.batches e).n + size q s (G.f.symm (G.batches e).dst) + size q s (G.batches e).dst ≤
        2*q+A-1) := by
  obtain ⟨hp,hm,hu,hv⟩ := G.shape e he
  have ha := G.h.six
  have hq := G.h.wide
  refine ⟨hp,?_,?_⟩
  · by_cases h : (G.batches e).src.val < 2*s
    · have hn : 2 ≤ (G.batches e).n := by omega
      simp only [size,G.jump _ h]
      split_ifs <;> omega
    obtain ⟨h₁,h₂⟩ := G.idle_size _ (G.pass _ (le_of_not_gt h))
    rw [G.f.symm_apply_apply] at h₂
    rw [h₁,h₂]
    omega
  intro ht
  obtain ⟨hi,h₁,h₂⟩ := hv ht
  obtain ⟨h₃,h₄⟩ := G.idle_size _ hi
  exact ⟨fun h => h₁ (congrArg Fin.val h),fun h => h₂ (congrArg Fin.val h),by omega⟩

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
