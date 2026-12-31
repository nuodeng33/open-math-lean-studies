import PoleData

/-! From the first l layers to every higher layer, without another
change of the generating equations. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

namespace Probe
variable (p : Probe S) (A : Set S)

theorem derivatives (r a : ℕ) (hr : 1 ≤ r) (ha : r + 1 ≤ a)
    (prev : Ideal.span A ^ r ≤ p.E (r-1)) (x : S) (hx : x ∈ A ^ a) :
    p.grad ⊆ (colonBy (p.E r) x : Set S) := by
  apply p.lower r hr x (prev (tailPower _ (by omega : r ≤ a) (member hx)))
  intro δ hδ
  apply prev
  apply tailPower _ (by omega : r ≤ a-1)
  exact loss A δ (p.leib δ hδ) (a-1) x
    (by rwa [show a-1+1=a by omega])

theorem twice (bud : p.Budget) (hom : ∀ x ∈ A, p.form x)
    (bd : ∀ x ∈ A, p.w x ≤ p.L)
    (r : ℕ) (hr : p.l < r) (prev : Ideal.span A ^ r ≤ p.E (r-1)) :
    Ideal.span A ^ (2*r) ≤ p.E r := by
  rw [generated, Ideal.span_le]
  intro z hz
  have hz' := hz
  rw [show 2*r = r+r by omega, pow_add] at hz'
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hz'
  have hform := p.productForm A hom _ _ hz
  have hlow := weighted A p.w p.L p.one p.prod bd _ _ hz
  have ht := p.vary r (by omega) x (prev (member hx)) y (prev (member hy))
  obtain ⟨B, cut, lo, mem⟩ := p.hilbert r (by omega) _ hform hlow ht
  exact p.detects bud r hr _ hform hlow
    (p.derivatives A r (2*r) (by omega) (by omega) prev _ hz) B cut lo mem

theorem next (bud : p.Budget) (hom : ∀ x ∈ A, p.form x)
    (bd : ∀ x ∈ A, p.w x ≤ p.L) (cut : p.Cut A)
    (r : ℕ) (hr : p.l < r) (prev : Ideal.span A ^ r ≤ p.E (r-1)) :
    Ideal.span A ^ (r+1) ≤ p.E r := by
  have high := p.twice A bud hom bd r hr prev
  by_cases he : r = 1
  · rwa [show r+1=2*r by omega]
  rw [generated, Ideal.span_le]
  intro z hz
  have hlow : p.w z ≤ 2*r*p.L :=
    (weighted A p.w p.L p.one p.prod bd _ _ hz).trans
      (Nat.mul_le_mul_right _ (by omega))
  refine p.detects bud r hr _ (p.productForm A hom _ _ hz) hlow
    (p.derivatives A r (r+1) (by omega) le_rfl prev _ hz) (A ^ (r-1))
    (p.cutsPow A cut _ (by omega)) ?_ ?_
  · intro v hv
    exact (weighted A p.w p.L p.one p.prod bd _ _ hv).trans
      (Nat.mul_le_mul_right _ (by omega))
  · intro v hv
    exact powersInColon (by omega : 1 ≤ r) high hz (member hv)

theorem allPowers (bud : p.Budget) (hom : ∀ x ∈ A, p.form x)
    (bd : ∀ x ∈ A, p.w x ≤ p.L) (cut : p.Cut A)
    (seed : ∀ r, r ≤ p.l → Ideal.span A ^ (r+1) ≤ p.E r) :
    ∀ r, Ideal.span A ^ (r+1) ≤ p.E r := by
  intro r
  induction r with
  | zero => exact seed 0 (Nat.zero_le _)
  | succ r ih =>
    by_cases h : r+1 ≤ p.l
    · exact seed _ h
    · exact p.next A bud hom bd cut (r+1) (by omega) ih

end Probe
end PolePowers
