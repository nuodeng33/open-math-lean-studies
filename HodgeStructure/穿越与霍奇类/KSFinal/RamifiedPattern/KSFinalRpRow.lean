import KSFinalRpPiece

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}
open scoped Classical

def row (A : Fin m → Finset (Fin n)) (β : Fin m → K) (i : Fin n)
    (z y : Jet K q) : Jet K q :=
  ∏ j, piece (i ∈ A j) j (z - constTerm K q (β j)) y

theorem row_centre (A : Fin m → Finset (Fin n)) (β : Fin m → K) (i : Fin n)
    (z : Jet K q) :
    row A β i z 0 = ∏ j, (z - constTerm K q (β j)) ^ span m := by
  simp only [row,same_centre]

theorem row_root (A : Fin m → Finset (Fin n)) {β : Fin m → K}
    (hβ : Function.Injective β) (i : Fin n) (hn : GoodOrder m N)
    (he : 0 < e) (hm : e ≤ 2*m) (hq : e*N+e*N ≤ q) :
    (∃ z : Jet K q, row A β i z (t K q ^ (e*N)) = 0) ↔
      ∃ j, i ∈ A j ∧ e = period j := by
  let _ := jet_local K q
  let p := fun j x => piece (i ∈ A j) j x (t K q ^ (e*N))
  let s := fun j => constTerm K q (β j)
  have hs : ∀ j k, j ≠ k → IsUnit (s j - s k) := fun _ _ h => apart hβ q h
  have hu : ∀ j x, IsUnit x → IsUnit (p j x) :=
    fun _ _ hx => piece_unit hx (nil_t K q (Nat.mul_pos he hn.1)) _ _
  refine (some_root hs hu).trans ?_
  exact exists_congr fun j => piece_root K (i ∈ A j) j hn he hm hq

/-- The upper cutoff is imposed on the family of tests, not on the
ambient ring or the definition of the row. The zero label competes at
the same ramification and the same depth. -/
def active (A : Fin m → Finset (Fin n)) (β : Fin m → K) (H N q e : ℕ)
    (i : Fin n) : Prop :=
  0 < e ∧ (¬ ∃ b c d w, QuarticJet.Lift H (t K q ^ e) b c d w) ∧
    ∃ z, row A β i z ((t K q ^ e) ^ N) = 0

theorem active_iff (A : Fin m → Finset (Fin n)) {β : Fin m → K}
    (hβ : Function.Injective β) (i : Fin n) (hn : GoodOrder m N)
    (hH : N+N ≤ H) (hq : q ≤ (2*m)*H) :
    active A β H N q e i ↔ ∃ j, i ∈ A j ∧ e = period j ∧ e * H ≤ q := by
  have hpos : 0 < H := by have := hn.1; omega
  have hr (he : 0 < e) (heq : e*H ≤ q) :
      (∃ z, row A β i z ((t K q ^ e) ^ N) = 0) ↔ ∃ j, i ∈ A j ∧ e = period j := by
    have hl := (Nat.mul_le_mul_left e hH).trans heq
    rw [Nat.mul_add] at hl
    rw [← pow_mul]
    exact row_root A hβ i hn he (Nat.le_of_mul_le_mul_right (heq.trans hq) hpos) hl
  rw [active,QuarticJet.exact_order,←pow_mul,monomial_zero,not_lt]
  constructor
  · rintro ⟨he,hl,hz⟩
    obtain ⟨j,hi,hh⟩ := (hr he hl).1 hz
    exact ⟨j,hi,hh,hl⟩
  · rintro ⟨j,hi,he,hl⟩
    have hp : 0 < e := by rw [he]; unfold period; omega
    exact ⟨hp,hl,(hr hp hl).2 ⟨j,hi,he⟩⟩

end RamifiedPattern
end
end KSFinal
