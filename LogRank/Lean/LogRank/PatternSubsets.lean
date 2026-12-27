module

public import LogRank.PatternProbability

/-! Count subsets, not injections. Fix one enumeration for each
subset. Permutations preserve both monochromatic events. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

abbrev Subsets (N m : ℕ) := {s : Finset (Fin N) // s.card = m}

def enumerate (s : Subsets N m) : Fin m ↪ Fin N :=
  (Fintype.equivOfCardEq (α := Fin m) (β := ↥s.val) (by
    rw [Fintype.card_fin,Fintype.card_coe,s.property])).toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem member (s : Subsets N m) (i : Fin m) : enumerate s i ∈ s.val := by
  unfold enumerate
  exact Subtype.property _

theorem detect {z : Sample N n q} (h : mono (graph z) m) :
    ∃ b : Bool, ∃ s : Subsets N m, pattern (fun _ _ => b) (directed (z ∘ enumerate s)) = 1 := by
  obtain ⟨b,a,ha⟩ := h
  let s : Subsets N m := ⟨univ.map a,by simp⟩
  refine ⟨b,s,pattern_full _ _ ?_⟩
  intro i j he
  obtain ⟨x,_,hx⟩ := mem_map.mp (show enumerate s i ∈ univ.map a from member s i)
  obtain ⟨y,_,hy⟩ := mem_map.mp (show enumerate s j ∈ univ.map a from member s j)
  change graph z (enumerate s i) (enumerate s j) = b
  rw [← hx,← hy]
  apply ha
  intro hf
  subst y
  exact he ((enumerate s).injective (hx.symm.trans hy))

theorem two_color_sample [Nonempty (Fin q)] (he : m ≤ 3^n*u) (hq : alphabet n m u ≤ q)
    (hp : 2 * (N.choose m:ℝ) * chance m < 1) :
    ∃ z : Sample N n q, ¬ mono (graph z) m := by
  let g (z : Sample N n q) (p : Bool × Subsets N m) :=
    pattern (fun _ _ => p.1) (directed (z ∘ enumerate p.2))
  have hh : (Fintype.card (Bool × Subsets N m):ℝ) * chance m < 1 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_finset_len,Fintype.card_fin]
    push_cast
    exact hp
  obtain ⟨z,hz⟩ := select_point g (fun _ _ => pattern_nn _ _)
    (fun p => embedding_pattern (fun _ _ => p.1) he hq (enumerate p.2)) hh inferInstance
  refine ⟨z,fun h => ?_⟩
  obtain ⟨b,s,hs⟩ := detect h
  exact (hz (b,s)).ne hs

end LogRank.FourTree
