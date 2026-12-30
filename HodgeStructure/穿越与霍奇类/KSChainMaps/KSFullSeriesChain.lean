import KSFullSeriesLinear

namespace KSSeries
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)

def valid (d : ℕ) (F : Array M N) :=
  (∀ p, order p (F p)) ∧ ∀ p, homogeneous A B (d+p) (F p)

def removal (d : ℕ) (F : Array M N) : Array M N
  | 0 => 0
  | p+1 => neg (d+p) • delta p (F p)

def internal (d : ℕ) (F : Array M N) : Array M N :=
  fun p => derive A B (d+p) (F p)

def diff (d : ℕ) (F : Array M N) :=
  internal A B d F + removal d F

theorem flat (d : ℕ) (F : Array M N) (k : ℕ) (x : KSBar.Group M) :
    total A (k+1) (removal d F) x =
      ∑ p ∈ range k, neg (d+p) • cap A (p+1) (delta p (F p)) x := by
  rw [total,sum_range_succ',AddMonoidHom.add_apply,
    show removal d F 0 = 0 from rfl,map_zero,AddMonoidHom.zero_apply,
    add_zero,AddMonoidHom.finsetSum_apply]
  apply sum_congr rfl
  intro p _
  rw [removal,map_zsmul]
  rfl

theorem shared (d p : ℕ) : neg (d+p+p) = neg d := by
  rw [Nat.add_assoc,KSDg.sum,KSDg.sum p p,KSDg.square,mul_one]

theorem component {d : ℕ} {F : Array M N} (h : valid A B d F) (p : ℕ) (x : KSBar.Group M) :
    B.D (cap A p (F p) x) - neg d • cap A p (F p) (A.D x) =
      cap A p (internal A B d F p) x +
      neg (d+p) • cap A (p+1) (delta p (F p)) x := by
  have g := KSCap.chain A B (h.1 p) (h.2 p)
  rw [shared] at g
  exact DFunLike.congr_fun g x

end
end KSSeries