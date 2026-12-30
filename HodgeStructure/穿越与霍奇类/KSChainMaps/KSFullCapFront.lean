import KSFullCapComposition

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {p : ℕ} {F : Word → M →+ N}

theorem deltaFocus (h : order p F) : order (p+1) (delta p F) := by
  intro w t r
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (neg i • ·)
  apply h
  intro j k
  exact r (if j < i then j else j+1) (by split <;> omega)

theorem firstSum (h : order p F) (r : ℕ) (w : Word) (x : M) :
    (∑ i ∈ range (p+1), neg i •
       atom r (advance p (omitAt i w)) (F (omitAt i w) x)) =
      atom r (advance (p+1) w) (delta p F w x) +
      neg p • atom r (advance (p+1) w) (F w x) := by
  calc
    _ = ∑ i ∈ range (p+1), neg i • atom r (advance (p+1) w) (F (omitAt i w) x) := by
      exact sum_congr rfl fun i hi => by rw [reach p i w (by simpa using mem_range.mp hi)]
    _ = _ := by
      rw [delta,sum_range_succ _ (p+1),AddMonoidHom.add_apply,map_add,AddMonoidHom.finsetSum_apply,
        map_sum,AddMonoidHom.smul_apply,map_zsmul,skip h w _ (by omega)]
      simp only [AddMonoidHom.smul_apply,map_zsmul]
      rw [pow_succ,mul_neg_one,neg_smul]
      unfold neg
      abel

theorem lastSum (h : order p F) (r : ℕ) (w : Word) (x : M) :
    (∑ i ∈ range (r+1), neg (p+1+i) •
       atom r (advance p (omitAt (p+1+i) w)) (F (omitAt (p+1+i) w) x)) =
      neg p • boundary (atom (r+1) (advance p w) (F w x)) -
      neg p • atom r (advance (p+1) w) (F w x) := by
  rw [boundarySucc,sum_range_succ' _ (r+1),KSUnary.head,
    show neg 0=1 by rfl,one_smul,smul_add,add_sub_cancel_right]
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [skip h w _ (by omega),show p+1+i=p+(i+1) by omega,past,KSDg.sum p (i+1),mul_smul]

theorem allFaces (h : order p F) (r : ℕ) (w : Word) (x : M) :
    (∑ i ∈ range (p+r+2), neg i •
       atom r (advance p (omitAt i w)) (F (omitAt i w) x)) =
      atom r (advance (p+1) w) (delta p F w x) +
      neg p • boundary (atom (r+1) (advance p w) (F w x)) := by
  rw [show p+r+2=(p+1)+(r+1) by omega,sum_range_add,firstSum h,lastSum h]
  abel

end
end KSCap