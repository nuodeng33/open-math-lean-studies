import EllipticBatch

namespace KSElliptic
open Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def required (q : ℕ) : ℕ := max 7 ((21-q)/2)

theorem floor (L : List (Batch V)) (q : ℕ) (hq : L.length ≤ q)
    (hd : finrank ℝ V = 19) (h : space L = ⊤) : required q ≤ total L := by
  have h1 := combined L
  rw [h,finrank_top,hd] at h1
  obtain ⟨h2,h3,h4⟩ := account L
  unfold required
  omega

theorem forced (L : List (Batch V)) (hq : L.length ≤ 6)
    (ht : total L = 7) (hd : finrank ℝ V = 19) (h : space L = ⊤) :
    singles L = 5 ∧ L.length = 6 ∧
      ∀ B ∈ L, B.plans.length = 1 → finrank ℝ (join B.plans) = 3 := by
  have h1 := combined L
  have hr : finrank ℝ (space L) = 19 := by rw [h,finrank_top,hd]
  obtain ⟨h2,h3,h4⟩ := account L
  have hs : singles L = 5 := by omega
  refine ⟨hs,by omega,?_⟩
  intro B hB he
  have := exactEach L (by omega) B hB
  simpa only [he,ite_true] using this

theorem modelCount (q : ℕ) (hq : 1 ≤ q) :
    let u := min q 6
    let singlesUsed := u - 1
    let commonDirections := 19 - 3 * singlesUsed
    commonDirections + 3 * singlesUsed = 19 ∧
    1 + singlesUsed ≤ q ∧
    (commonDirections + 1)/2 + singlesUsed = required q := by
  unfold required
  dsimp
  omega

theorem table (q : ℕ) (hq : 1 ≤ q) :
    required q = if q = 1 then 10 else if q ≤ 3 then 9 else if q ≤ 5 then 8 else 7 := by
  unfold required
  split_ifs <;> omega

end KSElliptic