module

public import RankCompetition.TR05.TwinLog
public import RankCompetition.TR05.TwinTransfer
public import RankCompetition.TR05.BandSeed

/-!
The coordinates on all planes give one genuine mixed configuration
on the three-factor Segre. The ambient dimension count includes exactly
five normalization equations for each block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

open Block Growth Mixed
variable {n : Fin 3 → ℕ} {k : ℕ}

open Confluence

theorem transport (p : Full n) (hn : ∀ i, 2 ≤ n i)
    (s : Frame (Fin (n 0)) (Fin (n 1)) I) (f : Fin k → I)
    (z : Row n (Fin k)) (hz : ∀ d, Clean z d)
    (hi : Function.Injective (Twin.block s f z)) :
    Function.Injective (assemble (model p) (input z)) := by
  refine transfer _ _ (sample (n:=n)) hi ?_ (count p hn k)
  intro w
  refine ⟨fun d => compress p (input z d) (changeData z w d),?_⟩
  funext q
  rw [assemble_apply]
  change (∑ d, model p (input z d) _) (atCell q) = _
  simp only [Finset.sum_apply,compress_apply,wide_entry z w _ (hz _)]
  rfl

theorem fit_of (p : Full n) (hn : ∀ i, 2 ≤ n i)
    (s : Frame (Fin (n 0)) (Fin (n 1)) I) (f : Fin k → I)
    (z : Row n (Fin k)) (hz : ∀ d, Clean z d)
    (hi : Function.Injective (Twin.block s f z)) : Band.Fits (chart p univ) k := by
  have ht := transport p hn s f z hz hi
  have hc (i) := nonzero z i (hz i)
  refine ⟨fun i => Mixed.place p (input z i),?_⟩
  intro u hu
  let v := fun i => convertData p (input z i) (u i)
  have hh : assemble (model p) (input z) v = 0 := by
    rw [assemble_apply]
    simp only [v,convert_apply p (hc _)]
    exact hu
  have hv := ht (hh.trans (map_zero _).symm)
  exact funext fun i => convert_kernel p (hc i) (u i) (congrFun hv i)

theorem fitted (p : Full n) (hn : ∀ i, 2 ≤ n i)
    {t m : ℕ} (hm : 0 < m) (hc : 2*m ≤ n 2)
    (ha : 2*t ≤ n 0) (hb : 2*t ≤ n 1)
    (ht : t ≤ k) (hk : k ≤ m*t)
    (h : 2*(k-t) + t*(n 0+n 1) ≤ n 0*n 1) : Band.Fits (chart p univ) k := by
  obtain ⟨P⟩ := plan hm hc ht hk
  obtain ⟨s⟩ := frame ha hb
  have : Nonempty (Fin (n 1)) := ⟨⟨0,by have := hn 1;omega⟩⟩
  have hg := P.generic_block s (by simpa using h)
  obtain ⟨z,hz,hi⟩ := (clean.and hg).some
  exact fit_of p hn s _ z hz hi

end RankCompetition.TR05.Twin
