import GermLog

open PowerSeries
namespace Germ

structure Jord (K : Type*) [Field K] (b c : ℕ) where
  s : ℕ
  large : 4 ≤ s
  M : ℕ → ℕ → K
  one : M 0 0 = 1
  upper : ∀ j, j+1 < s → M 0 (j+1) = 0
  move : ∀ i j, i+1 < s → j+1 < s → M (i+1) (j+1) = (b:K)/c * M i j

namespace Jord
variable {K : Type*} [Field K] {b c : ℕ} (J : Jord K b c)

def cubic (v : ℕ → K⟦X⟧) : Cubic K⟦X⟧ := ⟨v 1,v 2,v 3⟩

def start : Cubic K := ⟨J.M 1 0,J.M 2 0,J.M 3 0⟩

noncomputable def apply (v : ℕ → K⟦X⟧) (i : ℕ) : K⟦X⟧ :=
    ∑ j ∈ Finset.range J.s, C (J.M i j) * v j

theorem triangular (i j : ℕ) (hi : i < j) (hj : j < J.s) : J.M i j = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact J.upper _ hj
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [J.move i j (by omega) hj, ih j (by omega) (by omega), mul_zero]

theorem short (v : ℕ → K⟦X⟧) (i : ℕ) (hi : i < J.s) :
    J.apply v i = ∑ j ∈ Finset.range (i+1), C (J.M i j) * v j := by
  unfold apply
  symm
  apply Finset.sum_subset (Finset.range_mono (show i+1 ≤ J.s by omega))
  intro j hj hj'
  simp only [Finset.mem_range] at hj hj'
  rw [J.triangular _ _ (by omega) hj,map_zero,zero_mul]

theorem normal (v : ℕ → K⟦X⟧) (hv : v 0 = 1) :
    cubic (J.apply v) = J.start.lift.mul ((cubic v).scale (C ((b:K)/c))) := by
  have hs := J.large
  have s1 : 1 < J.s := by omega
  have s2 : 2 < J.s := by omega
  have s3 : 3 < J.s := by omega
  have e11 := J.move 0 0 s1 s1
  have e21 := J.move 1 0 s2 s1
  have e22 := J.move 1 1 s2 s2
  have e31 := J.move 2 0 s3 s1
  have e32 := J.move 2 1 s3 s2
  have e33 := J.move 2 2 s3 s3
  simp only [cubic,J.short _ 1 s1,J.short _ 2 s2,J.short _ 3 s3,
    Finset.sum_range_succ,Finset.sum_range_zero,hv,e11,e21,e22,e31,e32,e33,
    J.one,start,Cubic.mul,Cubic.lift,Cubic.scale,Cubic.mk.injEq,map_mul,map_one]
  refine ⟨?_,?_,?_⟩ <;> ring

end Jord
end Germ
