import LedgerAll

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]

def BranchData (r : ℤ) (u v w : I → ℤ) :=
  4 ≤ r ∧ 2 ∣ r ∧ ∀ i, 3 ≤ u i ∧ 3 ≤ v i ∧
    u i + v i = r+2 ∧ u i - v i = 3*w i ∧ 3 ∣ (u i + 2*v i)

theorem sameGenus {w : I → ℤ} (h : ∀ i, 0 < w i ∧ 4 ∣ w i) (g : ℤ) :
    ∃ (r : ℤ) (u v : I → ℤ), g ≤ r ∧ BranchData r u v w := by
  obtain ⟨B,hb⟩ := Finite.exists_le w
  let A := 3 * max 1 B + max 0 g + 4
  refine ⟨2*A-2,fun i => A + 3*(w i/2),fun i => A - 3*(w i/2),?_,?_,?_,?_⟩
  · unfold A; omega
  · unfold A; omega
  · omega
  · intro i
    obtain ⟨hp,hm⟩ := h i
    have hx := hb i
    dsimp
    unfold A
    omega

variable [DecidableEq C]

def charged (w : C × I → ℤ) (r : ℤ) (s : Set C) (L : ℤ) :=
  ∃ t : C × I → ℤ, (∀ p, p.1 ∉ s → t p = 0) ∧
    r * lengthOf t ≤ L ∧ charge w t = 0 ∧ ∃ x, sector Prod.fst w t x ≠ 0

theorem costUnits {r : ℤ} (hr : 0 < r) (w : C × I → ℤ) (s : Set C) (L : ℤ) :
    charged w r s L ↔ cross Prod.fst w s (L / r) := by
  unfold charged cross
  apply exists_congr
  intro t
  rw [Int.le_ediv_iff_mul_le hr,mul_comm r]

open FiniteHodge
theorem allPrices {N : ℤ} {T : Finset C → ℕ}
    (hN : 0 < N) (ht : OrderRule T N) (g : ℤ) :
    ∃ (n : Groups C → ℕ) (r D : ℤ)
      (u v w : C × (UnitSlots n × Bool) → ℤ),
      g ≤ r ∧ BranchData r u v w ∧
      (∀ p, 0 < w p ∧ 4 ∣ w p) ∧ sameInside w ∧ 0 < D ∧ 2 ∣ D ∧
      ∀ s : Finset C, ∀ L : ℤ, L ≤ N*D →
        (charged w r (s : Set C) L ↔ D*(T s:ℤ) ≤ L) := by
  obtain ⟨n,B,w,hB,hw,hi,hx⟩ := uniformInside hN ht
  obtain ⟨r,u,v,hg,ha⟩ := sameGenus hw g
  have hr : 0 < r := lt_of_lt_of_le (by decide) ha.1
  refine ⟨n,r,B*r,u,v,w,hg,ha,hw,hi,mul_pos hB hr,dvd_mul_of_dvd_right ha.2.1 _,?_⟩
  intro s L hL
  have hl : L / r ≤ N*B := Int.ediv_le_of_le_mul hr (by rwa [mul_assoc])
  rw [costUnits hr,hx s _ hl,Int.le_ediv_iff_mul_le hr,mul_right_comm]

end
end ParallelTrace
