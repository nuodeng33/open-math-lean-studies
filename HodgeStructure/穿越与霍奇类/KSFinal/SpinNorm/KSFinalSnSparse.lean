import KSFinalSnProbe
import Mathlib.Data.Nat.Choose.Basic

namespace KSFinal
namespace SpinNorm

/-- One generator from each singleton factor and at most two from the repeated
factor suffice. All basis coefficients in the test are zero or one. -/
theorem sparse_witness {K I J L : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (b : K)
    (E : I → Double K) (U : J → Pair K) (V' : L → Pair K)
    (he : Submodule.span K (Set.range E) = ⊤)
    (hu : Submodule.span K (Set.range U) = ⊤)
    (hv : Submodule.span K (Set.range V') = ⊤) :
    ∃ j l, (∃ i, measure a b (E i) (U j) (V' l) ≠ 0) ∨
      (∃ i k, i ≠ k ∧ measure a b (E i + E k) (U j) (V' l) ≠ 0) := by
  let x : Double K := ((1,0),(0,1))
  have z : measure a b x (1,0) (0,1) ≠ 0 := by simp [x,measure,pairDot,ha]
  obtain ⟨j, h⟩ := span_detects U hu (fun t => measure a b x t (0,1))
    (by intros; simp [measure,pairDot]; ring)
    (by intros; simp [measure,pairDot]; ring) (1,0) z
  obtain ⟨l, h'⟩ := span_detects V' hv (fun t => measure a b x (U j) t)
    (by intros; simp [measure,pairDot]; ring)
    (by intros; simp [measure,pairDot]; ring) (0,1) h
  exact ⟨j,l,probe_two a b _ _ E he x h'⟩

theorem trial_count : 8 * 8 * (8 + Nat.choose 8 2) = 2304 := by decide

end SpinNorm
end KSFinal
