module

public import LogRank.FreeCounting

/-! Convert the two subset sums to positive products with a free
column offset. The tests on the row side are actual columns, up to
bit reversal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {M : Matrix X Y ℝ} {S T : Finset Y}

def axis (S : Finset Y) : Fin (2*S.card) ≃ Bool × ↥S :=
  Fintype.equivOfCardEq (by simp)

def left (f : X → Y → Bool) (b : Bool) (S : Finset Y) (x : X) (k : Bool × ↥S) :=
  k.1 != decide (f x k.2.val = b)

def right [DecidableEq Y] (P N : Y → Finset Y) (S : Finset Y) (y : Y) (k : Bool × ↥S) :=
  decide (k.2.val ∈ if k.1 then N y else P y)

def tests (f : X → Y → Bool) (b : Bool) (S : Finset Y) (x : X) :=
  left f b S x ∘ axis S

def signs [DecidableEq Y] (P N : Y → Finset Y) (S : Finset Y) (y : Y) :=
  right P N S y ∘ axis S

variable [DecidableEq Y] {P N : Y → Finset Y}

theorem restricted (f : X → Y → Bool) (b : Bool) (h : T ⊆ S) (x : X) :
    total (colorMatrix f b) T x =
      ∑ i : ↥S, colorMatrix f b x i.val * bit (decide (i.val ∈ T)) := by
  let p := fun y => if y ∈ T then colorMatrix f b x y else 0
  have hs : ∑ i : ↥S, p i.val = ∑ i ∈ S, p i := sum_attach S p
  have he : S.filter (fun y => y ∈ T) = T := by
    ext y
    simp only [mem_filter,and_iff_right_of_imp (show y ∈ T → y ∈ S from fun hy => h hy)]
  unfold p at hs
  rw [← sum_filter (s := S),he] at hs
  simpa only [total,Finset.sum_apply,Matrix.col_apply,bit,decide_eq_true_eq,mul_ite,
    mul_one,mul_zero] using hs.symm

def Spans (M : Matrix X Y ℝ) (S : Finset Y) (P N : Y → Finset Y) :=
  ∀ y, P y ⊆ S ∧ N y ⊆ S ∧ M.col y = total M (P y) - total M (N y)

theorem split_signs (e : Spans (colorMatrix f b) S P N) :
    Fit f b (tests f b S) (signs P N S) := by
  let c := fun y => -(∑ i : ↥S, bit (decide (i.val ∈ N y)))
  refine ⟨fun _ => 0,c,fun _ => 1,fun _ => zero_le_one,fun x y => ?_⟩
  have he := congrFun (e y).2.2 x
  rw [Matrix.col_apply,Pi.sub_apply,restricted _ _ (e y).1,restricted _ _ (e y).2.1] at he
  have h₁ : (∑ i, bit (tests f b S x i) * bit (signs P N S y i)) =
      ∑ i : Bool × ↥S, bit (left f b S x i) * bit (right P N S y i) :=
    Fintype.sum_equiv (axis S) _ _ (fun _ => rfl)
  have ha (i : ↥S) : bit (left f b S x (false,i)) = colorMatrix f b x i.val := by
    simp [bit,left]
  have hb (i : ↥S) : bit (left f b S x (true,i)) = 1 - colorMatrix f b x i.val := by
    by_cases hh : f x i.val = b <;> simp [bit,left,hh]
  simp only [score,one_mul,h₁,Fintype.sum_prod_type,Fintype.sum_bool,ha,hb,c,
    right,Bool.false_eq_true,↓reduceIte,sub_mul,sum_sub_distrib,zero_add]
  rw [he]
  have : (0 : ℝ) < 1/4 := by norm_num
  apply lt_of_eq_of_lt _ this
  rw [abs_eq_zero]
  ring

theorem short_signed [Fintype X] [Fintype Y] (f : X → Y → Bool) (b : Bool) :
    ∃ (S : Finset Y) (P N : Y → Finset Y),
      S.card ≤ lengthCap (colorMatrix f b).rank ∧ Free (colorMatrix f b) S ∧
      Spans (colorMatrix f b) S P N ∧ Fit f b (tests f b S) (signs P N S) := by
  obtain ⟨S,hS,hm⟩ := maximal (colorMatrix f b)
  choose P hp N hn he using signed hS hm
  have h : Spans (colorMatrix f b) S P N := fun y => ⟨hp y,hn y,he y⟩
  exact ⟨S,P,N,hS.card,hS,h,split_signs h⟩

end LogRank.Literals
