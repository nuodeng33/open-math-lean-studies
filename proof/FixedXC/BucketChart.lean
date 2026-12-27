module

public import FixedXC.ThinRank
import Mathlib.Data.Fintype.Sigma

/-!
The selected coordinate map depends only on the projected columns and
the outer anchor rows. Holding them fixed keeps a single linear change
of coordinates valid when a central row is replaced.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Power

open Thinning
variable {n m r s : ℕ}

abbrev Chart (r m n : ℕ) :=
  (Fin (r+m+2*r) → Fin n) × (Σ j : Fin (r+1), Fin j.val → Fin r)

namespace Chart

abbrev size (C : Chart r m n) := C.2.1.val

theorem size_le (C : Chart r m n) : size C ≤ r := Nat.le_of_lt_succ C.2.1.isLt

def index (C : Chart r m n) (i : Wide (size C) m) : Fin n :=
  C.1 ⟨i.val, by have := size_le C; omega⟩

def position (C : Chart r m n) (i : Fin m) : Fin n := index C (middle (size C) i)

def rows (C : Chart r m n) (P : Fin n → Row r) (i : Wide (size C) m) : Row (size C) :=
  fun j ↦ P (index C i) (C.2.2 j)

def Valid (C : Chart r m n) (P : Fin n → Row r) : Prop :=
  Function.Injective (index C) ∧ (∃ σ, Oriented (rows C P) σ) ∧ Stable (rows C P) ∧
    ∀ w : Row r, ∃ c : Row (size C), ∀ i,
      eval (P (index C i)) w = eval (rows C P i) c

theorem select (hn : pooledBound r m ≤ n) (P : Fin n → Row r) :
    ∃ C : Chart r m n, Valid C P := by
  obtain ⟨v,hv⟩ := all_ranks (m := r+m+2*r) P hn
  obtain ⟨k,hk,a,hb,ha⟩ := column_basis (P ∘ v)
  let u := Fin.castLEOrderEmb (show k+m+2*k ≤ r+m+2*r by omega)
  obtain ⟨σ,_,ho,hs⟩ := ranked hv hk hb u
  let C : Chart r m n := ⟨v, ⟨⟨k,Nat.lt_succ_of_le hk⟩, a⟩⟩
  refine ⟨C,v.injective.comp u.injective,⟨σ,ho⟩,hs,fun w ↦ ?_⟩
  obtain ⟨c,hc⟩ := ha w
  exact ⟨c,fun i ↦ hc (u i)⟩

variable {C : Chart r m n} {P R : Fin n → Row r}

/-- The canonical orientation is the determinant of the first block of anchors. -/
def scale (C : Chart r m n) (P : Fin n → Row r) :=
  (Matrix.of (rows C P ∘ left m)).det

theorem Valid.signed (h : Valid C P) :
    scale C P ≠ 0 ∧ Oriented (rows C P) (scale C P) := by
  obtain ⟨σ,hσ⟩ := h.2.1
  have hl : StrictMono (left (r := size C) m) := fun _ _ h ↦ h
  let e := OrderEmbedding.ofStrictMono _ hl
  have hp : 0 < σ * scale C P := hσ e
  refine ⟨(mul_ne_zero_iff.mp hp.ne').2,fun f ↦ ?_⟩
  have hq := mul_pos hp (hσ f)
  rw [mul_mul_mul_comm] at hq
  exact pos_of_mul_pos_right hq (mul_self_nonneg _)

def transform (C : Chart r m n) (P : Fin n → Row r) (v : Row r) (j : Fin (size C)) :=
  scale C P * anchor (rows C P ∘ left m) (rows C P ∘ right m) j (v ∘ C.2.2)

theorem Valid.rapid (h : Valid C P) :
    Rapid 2 (fun i ↦ transform C P (P (position C i))) :=
  rapid_scaled h.signed.1 h.signed.2 h.2.2.1


/-- Freeze the original anchor vectors, before restricting the coordinate set. -/
def Compatible (C : Chart r m n) (P R : Fin n → Row r) : Prop :=
  (∀ j, R (index C (left m j)) = P (index C (left m j))) ∧
  (∀ j, R (index C (right m j)) = P (index C (right m j)))

theorem Compatible.left_eq (h : Compatible C P R) :
    rows C R ∘ left m = rows C P ∘ left m := by
  funext i j
  exact congrFun (h.1 i) (C.2.2 j)

theorem Compatible.right_eq (h : Compatible C P R) :
    rows C R ∘ right m = rows C P ∘ right m := by
  funext i j
  exact congrFun (h.2 i) (C.2.2 j)

theorem Compatible.fixed (h : Compatible C P R) :
    transform C R = transform C P := by
  funext i j
  unfold transform scale
  rw [h.left_eq, h.right_eq]

theorem Valid.compatible_rapid (h : Valid C R) (hC : Compatible C P R) :
    Rapid 2 (fun i ↦ transform C P (R (position C i))) := by
  rw [← hC.fixed]
  exact h.rapid

/-- The same reduced coefficient vector works for every compatible
replacement. The first anchor block determines its original coordinates. -/
theorem Valid.transfer (h : Valid C P) (w : Row r) :
    ∃ c : Row (size C), ∀ R : Fin n → Row r, Valid C R → Compatible C P R →
      ∀ i, eval (R (position C i)) w =
        eval (transform C P (R (position C i))) c := by
  obtain ⟨u,hu⟩ := h.2.2.2 w
  let L := rows C P ∘ left m
  let B := rows C P ∘ right m
  have hL : IsUnit (Matrix.of L) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.signed.1)
  have hz (j : Fin (size C)) : anchor L B j (L j) ≠ 0 := by
    have hp := anchor_pos h.signed.2 j (left m j) le_rfl
      (by change j.val ≤ size C + m + 2*j.val; omega)
    exact (mul_ne_zero_iff.mp hp.ne').2
  obtain ⟨c,hc⟩ := anchor_span L B hz (scale C P) h.signed.1 u
  refine ⟨c,fun R hR hC i ↦ ?_⟩
  obtain ⟨v,hv⟩ := hR.2.2.2 w
  have hEq : u = v := by
    apply (Matrix.mulVec_injective_of_isUnit hL)
    funext j
    change eval (rows C P (left m j)) u = eval (rows C P (left m j)) v
    have hj : rows C R (left m j) = rows C P (left m j) := congrFun hC.left_eq j
    rw [← hu, ← hC.1 j, hv, hj]
  subst v
  exact (hv (middle (size C) i)).trans (hc _)

end Chart

end FixedXC.Power
