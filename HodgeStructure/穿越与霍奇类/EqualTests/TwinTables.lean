import TwinRaw

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q k d n : ℕ}

def scheme (p q k d : ℕ) (b : Bool) (c : ℤ[X]) :=
  let y := raw (axis q) (p:ℤ[X]) k b
  powers (axis q^(k+1)+y*c) y d

theorem input_grid (p q : ℕ) (b : Bool) (h : d*(k+1)+2*k ≤ n) :
    stair p q ^ (n+1) ≤ pair (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b) ^ (d+1) := by
  have he : stair p q = pair (axis q) (p:ℤ[X]) := sup_comm _ _
  rw [he]
  cases b
  · apply grid _ _ (Nat.succ_pos k) (Nat.succ_pos k)
    rw [max_self]
    change d*(k+1)+(k+1)+(k+1) ≤ n+1+1
    omega
  · exact bent_grid _ _ (Nat.add_le_add_right h 1)

theorem both_content (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d*(k+1)+2*k ≤ n) (b : Bool) (c : ℤ[X]) :
    coefficients (relations (scheme p q k d b c) (law (q*p^n))) =
      pair (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b) := by
  have he := raw_rel hp hq k b
  have hx := shear_nonzero he (proper_stair hp hq) (raw_small _ _ _ _) c
  have hw := (sign_depth ho n q).trans (input_grid p q b hc)
  have ht := shear_pair (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b) c
  rw [←ht] at hw
  unfold scheme
  rw [rel_content hx (shear_prime he c) hd hw,ht]

theorem both_test (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d*(k+1)+2*k ≤ n) (b : Bool) (c : ℤ[X]) :
    let K := relations (opposite (scheme p q k d b c)) (law (q*p^n))
    ∀ v ∈ K, v ∈ localRows K (d+1) ↔
       v none ∈ pair (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b) := by
  dsimp only
  rw [opposite_space,←both_content hp hq ho hd hc b c]
  intro v hv
  simpa only [proper,Fintype.card_fin] using exact_test hv

end
end LocalArity
