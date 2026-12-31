import PoleTail
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-! A finite family of colon tests can be imposed on a common subsystem. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

def indexedWord {ι : Type*} (f : ι → S) {r : ℕ} (w : Fin r → ι) : S :=
  (List.ofFn fun i ↦ f (w i)).prod

theorem indexRange {ι : Type*} (f : ι → S) (r : ℕ) :
    Set.range (indexedWord f (r := r)) = Set.range f ^ r := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact Set.mem_pow.mpr ⟨fun i ↦ ⟨f (w i), w i, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨g, rfl⟩ := Set.mem_pow.mp hx
    let w := fun i ↦ Classical.choose (g i).property
    have hw : (fun i ↦ f (w i)) = (fun i ↦ (g i).val) := by
      funext i
      exact Classical.choose_spec (g i).property
    exact ⟨w, by rw [indexedWord, hw]⟩

theorem productCost {ι : Type*} (p : Probe S) (A : ι → Set S) (b : ℕ)
    (bounds : ∀ i, ∀ y ∈ A i, p.w y ≤ b) (is : Finset ι) :
    ∀ z ∈ ∏ i ∈ is, A i, p.w z ≤ is.card * b := by
  classical
  induction is using Finset.induction_on with
  | empty =>
    intro z hz
    rw [Finset.prod_empty, Set.mem_one] at hz
    simp [hz, p.one]
  | @insert i is no ih =>
    intro z hz
    rw [Finset.prod_insert no] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
    rw [Finset.card_insert_of_notMem no, Nat.succ_mul, add_comm]
    exact (p.prod x y).trans (Nat.add_le_add (bounds _ _ hx) (ih _ hy))

theorem oneSlot {ι : Type*} [Fintype ι] (A : ι → Set S) (g : ι → S) (I : Ideal S)
    (slot : ∀ i, A i ⊆ (colonBy I (g i) : Set S)) :
    Ideal.span (Set.range g) * Ideal.span (∏ i, A i) ≤ I := by
  classical
  rw [Ideal.span_mul_span, Ideal.span_le, Set.mul_subset_iff]
  rintro _ ⟨i, rfl⟩ y hy
  rw [← Finset.mul_prod_erase _ A (Finset.mem_univ i)] at hy
  obtain ⟨a, ha, b, _, rfl⟩ := Set.mem_mul.mp hy
  rw [← mul_assoc, mul_comm (g i)]
  exact Ideal.mul_mem_right _ _ (test.mp (slot i ha))

theorem cutProduct {ι : Type*} [Fintype ι] (p : Probe S)
    (one : p.Cut 1) (mul : ∀ A B, p.Cut A → p.Cut B → p.Cut (A * B))
    (B : ι → Set S) (cut : ∀ i, p.Cut (B i)) :
    p.Cut (∏ i, B i) :=
  Finset.prod_induction B p.Cut mul one (fun i _ ↦ cut i)

theorem preserveOld (A B : Set S) : Ideal.span (A^2 * B) ≤ Ideal.span A := by
  rw [← Ideal.span_mul_span, ← generated]
  exact Ideal.mul_le_left.trans (Ideal.pow_le_self (by decide))

theorem imposeNext {A B : Set S} {r : ℕ} (I : Ideal S)
    (step : Ideal.span A ^ (2*r) * Ideal.span B ≤ I) :
    Ideal.span (A^2 * B) ^ (r+1) ≤ I := by
  rw [← Ideal.span_mul_span, ← generated, mul_pow, ← pow_mul]
  exact (mul_le_mul' (tailPower _ (by omega : 2*r ≤ 2*(r+1))) (Ideal.pow_le_self
    (Nat.succ_ne_zero r))).trans step

end PolePowers
