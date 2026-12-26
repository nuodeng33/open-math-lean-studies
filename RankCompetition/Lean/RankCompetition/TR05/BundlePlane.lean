module

public import RankCompetition.TR05.BundleParts
public import RankCompetition.TR05.TwinFinish
public import RankCompetition.TR05.DoubleSearch

/-!
The coefficient-plane criterion can serve as a leaf of a recursive
split in arbitrary order. Repeated sizes are allowed, and membership
in the original tensor is tracked by an equivalence of modes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Radix.Doubles Search
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

def reverse (e : Fin h ≃ ↥S) (i : S) : ↥(univ : Finset (Fin h)) := ⟨e.symm i,mem_univ _⟩

theorem width_reverse (n : Fin d → ℕ) (e : Fin h ≃ ↥S) (j : ↥(univ : Finset (Fin h))) :
    sizeAt n (reverse e) j = n (e j) - 1 := by
  have hh : univ.filter (fun i => reverse e i = j) = {e j} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton,reverse,Subtype.ext_iff]
    rw [e.symm_apply_eq]
    exact Subtype.ext_iff
  rw [sizeAt,hh,sum_singleton]

theorem reshape (p : Full n) (e : Fin h ≃ ↥S)
    (hc : WorksAt (fun i => n (e i)) univ k) : Fits (chart p S) k := by
  exact group_fit p (fun i => p (e i)) (reverse e) (width_reverse n e)
    (hc (fun i => p (e i)))

theorem from_three {a b c m t : ℕ} (hn : ∀ i, 2 ≤ n i)
    (he : FitsList n S [a,b,c]) (hm : 0 < m) (hc : 2*m ≤ c)
    (ha : 2*t ≤ a) (hb : 2*t ≤ b) (ht : t ≤ k) (hk : k ≤ m*t)
    (hu : 2*(k-t) + t*(a+b) ≤ a*b) : WorksAt n S k := by
  obtain ⟨e,he⟩ := ordering he
  have h₀ : n (e 0) = a := he 0
  have h₁ : n (e 1) = b := he 1
  have h₂ : n (e 2) = c := he 2
  intro p
  refine reshape p (h:=3) e (fun q => ?_)
  apply Twin.fitted q (fun i => hn _) hm _ _ _ ht hk
  all_goals (simp only [h₀,h₁,h₂]; assumption)

end RankCompetition.TR05.Bundles
