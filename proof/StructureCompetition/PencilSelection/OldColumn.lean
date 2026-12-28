module

public import StructureCompetition.PencilSelection.OldQuotient

/-!
# The change of the determinant is a single column operation

PAIR-OBSTRUCTION.md §3, equation (6). Both quartic parameters
are unchanged. The last column gains a multiple of the middle
one, which is why that extra column is retained in the test.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure RatioShift (r s : ℕ → ℝ) (u v t : ℝ) : Prop where
  low : ∀ n, n < 8 → s n = r n
  row8 : s 8 = r 8-t
  row9 : s 9 = r 9
  row10 : s 10 = r 10+t*(u-r 2)
  row11 : s 11 = r 11+t*(v-r 3)

variable {r s : ℕ → ℝ} {u v t : ℝ}

theorem RatioShift.alpha (h : RatioShift r s u v t) : alphaQ s = alphaQ r := by
  rw [alphaQ,alphaQ,h.row9,h.low 2 (by decide),h.low 3 (by decide),
    h.low 6 (by decide),h.low 7 (by decide)]

theorem RatioShift.beta (h : RatioShift r s u v t) : betaQ s = betaQ r := by
  rw [betaQ,betaQ,h.row9,h.low 2 (by decide),h.low 3 (by decide),
    h.low 6 (by decide),h.low 7 (by decide)]

theorem RatioShift.minor (h : RatioShift r s u v t) (k m : ℝ) :
    pairedMinor s u v k m = pairedMinor r u v k m := by
  rw [pairedMinor,pairedMinor,h.alpha,h.beta,h.row8,h.row9,h.row10,h.row11,
    h.low 2 (by decide),h.low 3 (by decide),h.low 6 (by decide),h.low 7 (by decide)]
  rw [show r 10+t*(u-r 2)+alphaQ r*(r 8-t)+betaQ r*r 7 =
        r 10+alphaQ r*r 8+betaQ r*r 7+t*(u-r 2-alphaQ r) by ring,
    show r 11+t*(v-r 3)+alphaQ r*r 9+betaQ r*(r 8-t) =
        r 11+alphaQ r*r 9+betaQ r*r 8+t*(v-r 3-betaQ r) by ring,
    threeMinor_column]

variable {P : Prefix} {F G x y : ℝ[X]}

theorem ratio_shift (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hx : x ∈ P.V) (hy : y ∈ P.V) :
    RatioShift (ratioAt F G) (ratioAt (F+x) (G+y))
      (G.coeff 18-F.coeff 22/2) (G.coeff 17-F.coeff 21/2) (y.coeff 12) := by
  obtain ⟨Z,hz,he⟩ := old_quotient hs hx hy
  obtain ⟨h₀,h₁,h₂,h₃⟩ := old_series_rows hs hf hg hy he
  have hu (n : ℕ) :
      ratioAt (F+x) (G+y) n - ratioAt F G n =
        if 8 ≤ n then PowerSeries.coeff (n-8) Z else 0 := by
    rw [ratioAt,ratioAt,← map_sub,hz,PowerSeries.coeff_X_pow_mul']
  refine ⟨fun n hn => sub_eq_zero.mp ((hu n).trans (ite_eq_right hn.not_ge)),?_,?_,?_,?_⟩
  · have h := hu 8
    rw [ite_eq_left (by decide),show 8-8=0 by decide,h₀] at h
    linarith only [h]
  · exact sub_eq_zero.mp ((hu 9).trans ((ite_eq_left (by decide : 8 ≤ 9)).trans h₁))
  · have h := hu 10
    rw [ite_eq_left (by decide),show 10-8=2 by decide,h₂] at h
    linarith only [h]
  have h := hu 11
  rw [ite_eq_left (by decide),show 11-8=3 by decide,h₃] at h
  linarith only [h]

end
end StructureCompetition.PencilSelection
