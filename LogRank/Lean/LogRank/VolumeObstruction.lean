module

public import LogRank.KeepRemainder

/-! A negative answer to log-rank would exhibit a single
table and color defeating every pair of volume charts, even
inside very close coordinate classes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

open Corners
variable {x y : X}

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {b : Bool} {T : Potential X Y}

def Hard (A p : ℕ) :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : DecidableEq X) (_ : DecidableEq Y)
    (f : X → Y → Bool) (b : Bool),
    Nonempty (Chart (bitMatrix f)) ∧ Nonempty (Chart (bitMatrix (Function.swap f))) ∧
    ∀ (D : Chart (bitMatrix f)) (E : Chart (bitMatrix (Function.swap f)))
      (t : ℝ), 0 < t → t ≤ step (bitMatrix f).rank →
      Remains f b D E t (2^(A*height (bitMatrix f).rank^p))

theorem pay_extra (A p r : ℕ) :
    2^toll r * 2^(A*height r^p) ≤ 2^((100000+A)*height r^(p+4)) := by
  rw [← pow_add,Nat.add_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (height_pos r) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (height_pos r) (by omega)))

omit [Fintype X] [Fintype Y] in
theorem smaller {k' : ℕ} (h : Far f b T t k) (hh : k' ≤ k) : Far f b T t k' := by
  rcases h with ⟨y,S,hk,hS,hp⟩|⟨x,S,hk,hS,hp⟩
  · exact .inl ⟨y,S,hh.trans_lt hk,hS,hp⟩
  exact .inr ⟨x,S,hh.trans_lt hk,hS,hp⟩

theorem necessary (h : ¬Claim) (A p : ℕ) : Hard A p := by
  obtain ⟨X,Y,fx,fy,dx,dy,f,b,he,_⟩ := obstruction_iff.mp h (100000+A) (p+4)
  refine ⟨X,Y,fx,fy,dx,dy,f,b,chart _,chart _,fun D E t ht hs => ?_⟩
  have hu := he t D.cost (D.ready.1.test b _ ht hs)
  have hv : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,by linarith [(step_range (bitMatrix f).rank).2]⟩
  exact Chart.keep E hv (smaller hu (pay_extra _ _ _))

end LogRank.Charts
