import TwinProfile
import SpokePrime

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q k d n : ℕ}

def debit (p q k d n : ℕ) (b : Bool) (c : ℤ[X]) :=
  relations (opposite (scheme p q k d b c)) (law (q*p^n))

theorem both_orders (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d*(k+1)+2*k ≤ n) (b : Bool) (c : ℤ[X]) (m : ℕ) :
    let K := debit p q k d n b c
    row _ (m:ℤ[X]) ∈ K ∧
      (row _ (m:ℤ[X]) ∈ localRows K (d+1) ↔ p^((if b then 2*k else k)+1) ∣ m) := by
  intro K
  have h : row _ (m:ℤ[X]) ∈ K := by
    unfold K debit
    rw [opposite_space]
    exact constant_row _ _
  refine ⟨h,(both_test hp hq ho hd hc b c _ h).trans ?_⟩
  cases b
  · exact (two_orders hp hq k m).1
  · exact (two_orders hp hq k m).2

theorem both_images (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d*(k+1)+2*k ≤ n) (c e : ℤ[X])
    {S : Type*} [CommRing S] (f : ℤ[X] →+* S) (h : ∀ x y : S, x ∣ y ∨ y ∣ x) :
    (coefficients (relations (scheme p q k d false c) (law (q*p^n)))).map f =
    (coefficients (relations (scheme p q k d true e) (law (q*p^n)))).map f := by
  rw [both_content hp hq ho hd hc, both_content hp hq ho hd hc]
  exact tested p q k f h

theorem counter (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d*(k+1)+2*k ≤ n) (hk : 0 < k) (c e : ℤ[X]) :
    let L := debit p q k d n false c
    let H := debit p q k d n true e
    let v := row (Fin (d+1)) ((p:ℤ[X])^(k+1))
    v ∈ L ∧ v ∈ H ∧ v ∈ localRows L (d+1) ∧ v ∉ localRows H (d+1) := by
  have h1 := both_orders hp hq ho hd hc false c (p^(k+1))
  have h2 := both_orders hp hq ho hd hc true e (p^(k+1))
  simp only [Nat.cast_pow, Bool.false_eq_true,ite_false,ite_true] at h1 h2
  exact ⟨h1.1,h2.1,h1.2.mpr (dvd_refl _),fun h =>
    (not_le_of_gt (show k+1 < 2*k+1 by omega))
      ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (h2.2.mp h))⟩

end
end LocalArity
