import BalancePositive
import BalanceEdge

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}
variable {T : Type*} {a b : T → I}

variable [Fintype T] [DecidableEq I] {r : T → ℝ}

theorem positive (hp : bipolar (arc a b) s) (hc : connects (arc a b))
    (hr : ∀ e, 0 < r e) :
    stable (arc a b) (fun i => allocation s a b r i * s i) := by
  refine (strictDual (zero r)).mpr ?_
  intro v hv hd
  obtain ⟨k,l,hkl⟩ := hd
  let S := univ.filter (fun i => v k < v i)
  have hS : ∀ i, i ∈ S ↔ v k < v i := by simp [S]
  have ha : Upper (arc a b) S := fun i j h h' =>
    (hS j).mpr (lt_of_lt_of_le ((hS i).mp h') (hv _ _ h))
  have hn : S ≠ univ := fun h => (lt_irrefl _) ((hS k).mp (by rw [h]; exact mem_univ _))
  obtain ⟨_,_,⟨e,rfl,rfl⟩,h₁,h₂⟩ := hc S ha ⟨l,(hS l).mpr hkl⟩ hn
  have he : v (a e) < v (b e) :=
    lt_of_le_of_lt (not_lt.mp (fun hx => h₁ ((hS _).mpr hx))) ((hS _).mp h₂)
  have hs (j : T) := hp.2 (a j) (b j) ⟨j,rfl,rfl⟩
  simp_rw [mul_assoc]
  rw [average (u:=fun i => s i * v i)]
  apply sum_neg' _ ⟨e,mem_univ _,?_⟩
  · intro j _
    obtain ⟨h1,h2⟩ := hs j
    rw [productBond]
    have hu := sub_nonpos.mpr (hv (a j) (b j) ⟨j,rfl,rfl⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (hr j).le (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hu (mul_pos h1 (neg_pos.mpr h2)).le)
      (sub_pos.mpr (lt_trans h2 h1)).le)
  · obtain ⟨h1,h2⟩ := hs e
    rw [productBond]
    exact mul_neg_of_pos_of_neg (hr e) (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr he) (mul_pos h1 (neg_pos.mpr h2)))
      (sub_pos.mpr (lt_trans h2 h1)))

end
end JointSlope
