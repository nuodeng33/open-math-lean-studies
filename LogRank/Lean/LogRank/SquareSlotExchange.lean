module

public import LogRank.SquareSlotLeading

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} {d : ℕ}

/-- Permutation invariance within a single word, as holds on moments. -/
def central (v : Key Z d → ℝ) : Prop :=
  ∀ a b : Key Z d, a.val.Perm b.val → v a = v b

theorem central_of_span {v : Key Z d → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := d)))) :
    central v := by
  intro a b h
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z,rfl⟩ := hw
    exact (h.map z).prod_eq
  | zero => rfl
  | add x y hx hy h₁ h₂ => simp [h₁,h₂]
  | smul c x hx h₁ => simp [h₁]

variable [Fintype Z] {v : Key Z d → ℝ}

theorem merge_zero_long (a b : Key Z d) (h : d < a.val.length+b.val.length)
    (v : Key Z d → ℝ) : ((merge Z d)ᵀ *ᵥ v) (a,b) = 0 := by
  simp [mulVec,dotProduct,merge_too_long _ _ _ h]

theorem central.merge_pair (hv : central v)
    (a b u w : Key Z d) (h : (a.val ++ b.val).Perm (u.val ++ w.val)) :
    ((merge Z d)ᵀ *ᵥ v) (a,b) = ((merge Z d)ᵀ *ᵥ v) (u,w) := by
  have he := h.length_eq
  simp only [List.length_append] at he
  rcases le_or_gt (a.val.length + b.val.length) d with hs|hs
  · have hu : u.val.length + w.val.length ≤ d := he ▸ hs
    exact (merge_read a b hs v).trans ((hv (Jet.append a b hs) (Jet.append u w hu) h).trans
      (merge_read u w hu v).symm)
  rw [merge_zero_long _ _ hs,merge_zero_long _ _ (he ▸ hs : d < u.val.length+w.val.length)]

theorem central.hankel (hv : central v) (c : Key Z d → ℝ) :
    central (Square.hankel v *ᵥ c) := by
  intro a b h
  have he : a = empty Z d ↔ b = empty Z d := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact ⟨fun ha => List.length_eq_zero_iff.mp (h.length_eq ▸
        (by rw [ha];rfl : a.val.length = 0)),
      fun hb => List.length_eq_zero_iff.mp (h.length_eq.symm ▸
        (by rw [hb];rfl : b.val.length = 0))⟩
  refine sum_congr rfl fun z _ => ?_
  simp only [Square.hankel,of_apply,he,hv.merge_pair a z b z (h.append_right z.val)]

theorem central.swap (hv : central v) (x y : Key Z d → ℝ) :
    v ⬝ᵥ concat x y = v ⬝ᵥ concat y x := by
  rw [concat,concat,adjoint,adjoint,dotProduct,dotProduct]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨a,b⟩
  simp only [Equiv.prodComm_apply,Prod.swap,Moment.tens]
  rw [hv.merge_pair a b b a List.perm_append_comm,mul_comm (x a) (y b)]

theorem hankel_empty (v : Key Z d → ℝ) (a : Key Z d) :
    hankel v (empty Z d) a = 0 := by simp [hankel]

theorem hankel_out (v c : Key Z d → ℝ) :
    (hankel v *ᵥ c) (empty Z d) = 0 := by simp [mulVec,dotProduct,hankel_empty]

theorem hankel_dot (v x c : Key Z d → ℝ) :
    x ⬝ᵥ (hankel v *ᵥ c) = v ⬝ᵥ concat (clean x) c := by
  rw [concat,adjoint (merge Z d),dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [mulVec,dotProduct,Moment.tens,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : a = empty Z d
  · simp [ha,hankel_empty,clean_nil]
  simp only [hankel,of_apply,ha,ite_false,clean,present,one_mul,mulVec,dotProduct]
  exact mul_left_comm _ _ _

theorem hankel_product (v x y c : Key Z d → ℝ) :
    (hankel v *ᵥ c) ⬝ᵥ concat (clean x) (clean y) =
      x ⬝ᵥ (hankel v *ᵥ concat (clean y) c) := by
  rw [dotProduct_comm,hankel_dot,hankel_dot,clean_of,concat_assoc]
  rw [concat_nil,clean_nil,zero_mul]

end LogRank.Square
