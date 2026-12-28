module

public import LogRank.FastInvPowers

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k s h : ℕ} {f g : Coef Z d}

theorem rd_degree (H : Op Z d) (x : Key Z d → ℂ)
    (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k) (n : ℕ) (hn : k < n) :
    rd H x f n = 0 := by
  rw [rd,read_degree H hz f (fun _ h => hf _ (hn.trans_le h))]
  simp [poly]

theorem rd_vanish (H : Op Z d) (x : Key Z d → ℂ) (n : ℕ) :
    rd H x 0 n = 0 := by simp [rd,poly,read]

theorem take_reduces (hf : DegreeLE f (k+1)) {a : Key Z d} (ha : a ≠ empty Z d) :
    DegreeLE (slice f a) k := by
  have hp : 0 < a.val.length := List.length_pos_iff.mpr fun h => ha (Subtype.ext h)
  exact fun b hb => slice_shrink hf _ _ (by omega)

theorem take_vanish (hf : DegreeLE f 0) {a : Key Z d} (ha : a ≠ empty Z d) :
    slice f a = 0 := by
  have hp : 0 < a.val.length := List.length_pos_iff.mpr fun h => ha (Subtype.ext h)
  exact funext fun b => slice_shrink hf _ _ (by omega)

variable (H : Op Z d) (x : Key Z d → ℂ)

theorem both_active {a : Duo Z d} (h : bothWeight H x a ≠ 0) :
    a.1 ≠ empty Z d ∧ a.2 ≠ empty Z d := by
  obtain ⟨a,b⟩ := a
  constructor
  · intro he
    dsimp only at he
    apply h
    simp [bothWeight,shared_entry,present,he]
  · intro he
    dsimp only at he
    apply h
    simp [bothWeight,shared_entry,present,he]

theorem both_restrict {F G : PairF Z d} (he : ∀ u v : Coef Z d, DegreeLE u s →
    DegreeLE v s → F u v = G u v) (hk : s+h = k)
    (hf : DegreeLE f k) (hg : DegreeLE g k) :
    (bothOp H x ^ h) F f g = (bothOp H x ^ h) G f g := by
  subst k
  induction h generalizing f g with
  | zero =>
    rw [pow_zero]
    exact he _ _ hf hg
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    unfold bothOp at *
    rw [shift_apply,shift_apply]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : bothWeight H x a = 0
    · rw [ha,zero_mul,zero_mul]
    have hh := both_active H x ha
    exact congrArg (_ * ·) (ih (take_reduces hf hh.1) (take_reduces hg hh.2))

theorem both_zero {F : PairF Z d} (he : F 0 0 = 0) (h : ℕ) :
    (bothOp H x ^ h) F 0 0 = 0 := by
  induction h with
  | zero => rw [pow_zero]; exact he
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp]
    have hz (a : Key Z d) : slice (0 : Coef Z d) a = 0 := by funext b; simp [slice]
    unfold bothOp at *
    rw [shift_apply]
    exact sum_eq_zero fun a _ => by rw [hz,hz,ih,mul_zero]

theorem both_excess {F : PairF Z d} (he : F 0 0 = 0)
    (hk : k < h) (hf : DegreeLE f k) (hg : DegreeLE g k) :
    (bothOp H x ^ h) F f g = 0 := by
  induction h generalizing k f g with
  | zero => omega
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp]
    unfold bothOp at *
    rw [shift_apply]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : bothWeight H x a = 0
    · rw [ha,zero_mul]
    have hh := both_active H x ha
    apply mul_eq_zero_of_right
    cases k with
    | zero =>
      rw [take_vanish hf hh.1,take_vanish hg hh.2]
      exact both_zero H x he h
    | succ k =>
      exact ih (by omega : k < h) (take_reduces hf hh.1) (take_reduces hg hh.2)

end LogRank.Square.Fast
