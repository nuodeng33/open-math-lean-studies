import PolarJetContraction

namespace PolarJet

variable {I V : Type*} [AddCommGroup V] {E : Atlas I V}

/-- Inputs of order at most p are in level p+1. -/
structure Depth (E : Atlas I V) where
  layer : ℕ → AddSubgroup V
  drop : ∀ i t x, x ∈ layer t → E.h i x ∈ layer (t-1)
  vanish : ∀ x, x ∈ layer 0 → x = 0

theorem corr_length (F : Depth E) {x : V} {n : ℕ} (hx : x ∈ F.layer n)
    (L : List I) : corr E x L ∈ F.layer (n-L.length) := by
  induction L with
  | nil => simpa only [corr,List.length_nil,Nat.sub_zero] using hx
  | cons i K ih =>
    rw [corr,List.length_cons,← Nat.sub_sub]
    exact F.drop i _ _ ih

theorem corr_zero (F : Depth E) {x : V} {p : ℕ} (hx : x ∈ F.layer (p+1))
    {L : List I} (hl : p < L.length) : corr E x L = 0 := by
  apply F.vanish
  simpa only [Nat.sub_eq_zero_of_le (show p+1 ≤ L.length by omega)] using corr_length F hx L

theorem proj_zero (F : Depth E) {x : V} {p : ℕ} (hx : x ∈ F.layer (p+1))
    {L : List I} (hl : p+1 < L.length) : proj E x L = 0 := by
  cases L with
  | nil => rfl
  | cons i K =>
    rw [List.length_cons] at hl
    rw [proj,corr_zero F hx (show p < K.length by omega),map_zero]

theorem proj_window (F : Depth E) {x : V} {p k : ℕ} (hx : x ∈ F.layer (p+1))
    (L : List I) (visible : proj E x L ≠ 0) (trunc : 2*p+1 ≤ L.length+k) :
    2*p-k < L.length ∧ L.length ≤ p+1 ∧ p ≤ 2*p+1-L.length := by
  have hs : L.length ≤ p+1 := le_of_not_gt fun h => visible (proj_zero F hx h)
  have hn : L ≠ [] := by rintro rfl; exact visible rfl
  have hl := List.length_pos_iff.mpr hn
  omega

structure Preserves (E : Atlas I V) (J : AddSubgroup V) : Prop where
  h : ∀ i x, x ∈ J → E.h i x ∈ J
  r : ∀ i x, x ∈ J → E.r i x ∈ J

theorem keep_corr {J : AddSubgroup V} (H : Preserves E J)
    {x : V} (hx : x ∈ J) (L : List I) : corr E x L ∈ J := by
  induction L with
  | nil => exact hx
  | cons i K ih => exact H.h i _ ih

theorem keep_proj {J : AddSubgroup V} (H : Preserves E J)
    {x : V} (hx : x ∈ J) (L : List I) : proj E x L ∈ J := by
  cases L with
  | nil => exact J.zero_mem
  | cons i K => exact H.r i _ (keep_corr H hx K)

end PolarJet
