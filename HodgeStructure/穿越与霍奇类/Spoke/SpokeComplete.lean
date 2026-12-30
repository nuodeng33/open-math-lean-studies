import SpokeShear

namespace LocalArity
open Finset Polynomial
noncomputable section

theorem table_law {p q i j n d : ℕ} (hp : p.Prime) (hq : 0 < q) (ho : Odd p) (hd : 0 < d)
    (hc : d * max (i+1) (j+1) + i+j ≤ n) (hu : ¬p ∣ (i+j).choose i) (c : ℤ[X]) :
    let w := shifted_base p q i j d c
    let K := relations (opposite w) (law (q*p^n))
    (∀ v ∈ K, v ∈ localRows K (d+1) ↔ v none ∈ box p q i j) ∧
    (∀ m : ℕ, row _ (m:ℤ[X]) ∈ K ∧
      (row _ (m:ℤ[X]) ∈ localRows K (d+1) ↔ p^(i+j+1) ∣ m)) := by
  have he := shear_content hp hq ho hd hc c
  intro w K
  have ha : ∀ v ∈ K, v ∈ localRows K (d+1) ↔ v none ∈ box p q i j := by
    unfold K
    rw [opposite_space,←he]
    intro v hv
    simpa only [proper,Fintype.card_fin] using exact_test hv
  refine ⟨ha,fun m => ?_⟩
  have h : row _ (m:ℤ[X]) ∈ K := by
    unfold K
    rw [opposite_space]
    exact constant_row _ _
  exact ⟨h,(ha _ h).trans (box_order hp hq hu m)⟩

def exampleFamily (c : ℤ[X]) :=
    relations (opposite (shifted_base 3 4 1 1 4 c)) (law 236196)

set_option maxHeartbeats 1000000 in
theorem order_twenty_seven :
    Nat.Prime 472393 ∧ 472393 = 2*(4*3^10)+1 ∧
    ∀ c : ℤ[X], (∀ v ∈ exampleFamily c, v ∈ localRows (exampleFamily c) 5 ↔
      v none ∈ box 3 4 1 1) ∧
    (∀ m : ℕ, row _ (m:ℤ[X]) ∈ exampleFamily c ∧
      (row _ (m:ℤ[X]) ∈ localRows (exampleFamily c) 5 ↔ 27 ∣ m)) := by
  refine ⟨by norm_num,by norm_num,fun c => ?_⟩
  exact table_law (p:=3) (q:=4) (i:=1) (j:=1) (n:=10) (d:=4)
    Nat.prime_three (by decide) (by decide) (by decide) (by decide) (by decide) c

end
end LocalArity
