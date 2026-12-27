module

public import StructureCompetition.PencilSelection.ResidueLimit

/-!
# Continuity of the full mixed determinant

PAIR-OBSTRUCTION.md §3. At a standard pair the two nonzero
negative coefficients are the only variable denominators. Terms
of the determinant are read directly from the pair itself.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {p q : ℕ → ℝ[X]} {F G : ℝ[X]}

theorem CoeffLimit.mixedMinor_tendsto (hp : CoeffLimit p F) (hq : CoeffLimit q G)
    (hs : StandardPair F G) (he : ∀ᶠ n in atTop, StandardPair (p n) (q n))
    (ha : ratioAt F G 6 ≠ 0) (hb : ratioAt F G 7 ≠ 0) :
    Tendsto (fun n => mixedMinor (p n) (q n)) atTop (𝓝 (mixedMinor F G)) := by
  have r := hp.ratioAt_tendsto hq hs he
  have ht : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hz := ((r 9).add ((r 2).mul (r 7))).add ((r 3).mul (r 6))
  have hα := (r 2).sub (hz.div (ht.mul (r 7)) (mul_ne_zero (by norm_num) hb))
  have hβ := (r 3).sub (hz.div (ht.mul (r 6)) (mul_ne_zero (by norm_num) ha))
  obtain ⟨hk,hm⟩ := (hq.read.divide hα hβ).residue hα hβ
  have hu := (((hq 18).sub ((hp 22).div_const 2)).sub (r 2)).sub hα
  have hv := (((hq 17).sub ((hp 21).div_const 2)).sub (r 3)).sub hβ
  have hx := ((r 10).add (hα.mul (r 8))).add (hβ.mul (r 7))
  have hy := ((r 11).add (hα.mul (r 9))).add (hβ.mul (r 8))
  exact ((((r 6).mul hv).mul hk).sub (((r 7).mul hu).mul hk)).add
    (hm.mul ((hu.mul hy).sub (hv.mul hx)))

end
end StructureCompetition.PencilSelection
