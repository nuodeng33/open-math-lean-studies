import PoleProducts

/-! Each early step takes ordinary powers of equations and a product
of low-degree supplementary tests. The cardinal bound counts ordered words. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

def coeff (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => 2 * coeff k a + k ^ (2*(a+1)) * (a+1)

structure Entry (p : Probe S) where
  γ : ℕ
  room : ∀ r, r ≤ p.l → coeff p.k r * γ ≤ p.L
  cutOne : p.Cut 1
  combine : ∀ A B, p.Cut A → p.Cut B → p.Cut (A * B)
  forms : ∀ B, p.Cut B → ∀ x ∈ B, p.form x
  pick : ∀ B, p.Cut B → ∀ b, (∀ x ∈ B, p.w x ≤ b) →
    ∃ f : Fin p.k → S, p.Cut (Set.range f) ∧
      (∀ x ∈ Set.range f, p.w x ≤ b) ∧ Ideal.span (Set.range f) ≤ Ideal.span B
  start : ∃ B : Set S, p.Cut B ∧ (∀ x ∈ B, p.w x ≤ γ) ∧ B ⊆ (p.E 0 : Set S)
  cheap : ∀ r, 1 ≤ r → r ≤ p.l → ∀ z, p.form z → p.w z ≤ 2*r*p.L →
    p.theta ⊆ (colonBy (p.E r) z : Set S) →
    ∃ B : Set S, p.Cut B ∧ (∀ x ∈ B, p.w x ≤ r*γ) ∧ B ⊆ (colonBy (p.E r) z : Set S)

namespace Entry
variable {p : Probe S} (u : Entry p)

def Ready (r : ℕ) (A : Set S) : Prop :=
  p.Cut A ∧ (∀ x ∈ A, p.w x ≤ coeff p.k r * u.γ) ∧
  ∀ j, j ≤ r → Ideal.span A ^ (j+1) ≤ p.E j

theorem beginFrame : ∃ f : Fin p.k → S, u.Ready 0 (Set.range f) := by
  obtain ⟨B, cut, bound, mem⟩ := u.start
  obtain ⟨f, hf, bf, incl⟩ := u.pick B cut _ bound
  refine ⟨f, hf, by simpa [coeff] using bf, ?_⟩
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj, zero_add, pow_one]
  exact incl.trans (Ideal.span_le.mpr mem)

theorem slots (r : ℕ) (hr : r+1 ≤ p.l) (A : Set S) (ready : u.Ready r A)
    (z : S) (hz : z ∈ A ^ (2*(r+1))) :
    ∃ B : Set S, p.Cut B ∧ (∀ x ∈ B, p.w x ≤ (r+1)*u.γ) ∧
       B ⊆ (colonBy (p.E (r+1)) z : Set S) := by
  have low : ∀ x ∈ A, p.w x ≤ p.L :=
    fun x hx ↦ (ready.2.1 x hx).trans (u.room r (by omega))
  apply u.cheap (r+1) (by omega) hr z (p.productForm A (u.forms _ ready.1) _ z hz)
    (weighted A p.w p.L p.one p.prod low _ z hz)
  rw [show 2*(r+1) = (r+1)+(r+1) by omega, pow_add] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz
  exact p.vary (r+1) (by omega) x (ready.2.2 r le_rfl (member hx))
    y (ready.2.2 r le_rfl (member hy))

theorem shrink (r : ℕ) (hr : r+1 ≤ p.l) (f : Fin p.k → S)
    (ready : u.Ready r (Set.range f)) :
    ∃ B : Set S, p.Cut B ∧
      (∀ x ∈ B, p.w x ≤ p.k ^ (2*(r+1)) * ((r+1)*u.γ)) ∧
      (Ideal.span (Set.range f) ^ (2*(r+1))) * Ideal.span B ≤ p.E (r+1) := by
  classical
  let g := indexedWord f (r := 2*(r+1))
  have get := fun i ↦ u.slots r hr _ ready (g i)
    (show g i ∈ Set.range f ^ (2*(r+1)) by rw [← indexRange]; exact ⟨i, rfl⟩)
  let A := fun i ↦ Classical.choose (get i)
  have a := fun i ↦ Classical.choose_spec (get i)
  refine ⟨∏ i, A i, cutProduct p u.cutOne u.combine A (fun i ↦ (a i).1), ?_, ?_⟩
  · intro x hx
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      productCost p A _ (fun i ↦ (a i).2.1) Finset.univ x hx
  · rw [generated, ← indexRange]
    exact oneSlot A g (p.E (r+1)) (fun i ↦ (a i).2.2)

end Entry
end PolePowers
