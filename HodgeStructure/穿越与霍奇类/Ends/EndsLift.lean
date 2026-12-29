import EndsLower
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
noncomputable section
namespace EndCosts
open scoped Classical
variable {ι α : Type*} [Fintype α]
variable {β : Type*} [Fintype β]

def sign (x : Bool) : ℤ := if x then 1 else -1

def parity (z : β → Bool) : ℤ := ∏ j, sign (z j)

def invert (z : β → Bool) : β → Bool := fun j => !(z j)

def allBut (i : β) (z : β → Bool) : β → Bool := fun j =>
  if j = i then z j else !(z j)

theorem sign_flip (x : Bool) : sign (!x) = -sign x := by
  cases x <;> decide

omit [Fintype β] in
theorem invert_inv : Function.Involutive (@invert β) := by
  intro z
  funext j
  simp [invert]

omit [Fintype β] in
theorem allBut_inv (i : β) : Function.Involutive (allBut i) := by
  intro z
  funext j
  by_cases e : j = i <;> simp [allBut,e]

omit [Fintype β] in
theorem product_neg (z : β → Bool) (S : Finset β) :
    ∏ j ∈ S, sign (!(z j)) = (-1:ℤ)^#S * ∏ j ∈ S, sign (z j) := by
  simp only [sign_flip,← neg_one_mul (sign _),prod_mul_distrib,prod_const]

theorem parity_inv (h : Even (Fintype.card β)) (z : β → Bool) :
    parity (invert z) = parity z := by
  unfold parity invert
  rw [product_neg,card_univ,h.neg_one_pow,one_mul]

theorem parity_tail (h : Even (Fintype.card β)) (i : β) (z : β → Bool) :
    parity (allBut i z) = -parity z := by
  have hi : i ∈ (univ : Finset β) := mem_univ _
  have he : (-1:ℤ)^#(univ.erase i) = -1 := by
    have hp : (-1:ℤ)^#(insert i (univ.erase i)) = 1 := by
      rw [insert_erase hi,card_univ,h.neg_one_pow]
    rw [card_insert_of_notMem (notMem_erase _ _),pow_succ,mul_neg_one] at hp
    omega
  have hx : ∏ j ∈ univ.erase i, sign (allBut i z j) =
      ∏ j ∈ univ.erase i, sign (!(z j)) := by
    apply prod_congr rfl
    intro j hj
    simp [allBut,(mem_erase.mp hj).1]
  unfold parity
  rw [← mul_prod_erase _ _ hi, hx,product_neg,he,
      ← mul_prod_erase _ (fun j => sign (z j)) hi]
  simp [allBut]

def extend (v : α → Row ι) (p : α × (β → Bool)) : Row (ι ⊕ β)
  | .inl i => parity p.2 * v p.1 i
  | .inr j => sign (p.2 j)

def headPerm (e : Equiv.Perm α) : Equiv.Perm (α × (β → Bool)) :=
  Equiv.prodCongr e (Function.Involutive.toPerm invert invert_inv)

def tailPerm (i : β) : Equiv.Perm (α × (β → Bool)) :=
  Equiv.prodCongr (Equiv.refl _) (Function.Involutive.toPerm (allBut i) (allBut_inv i))

variable [DecidableEq β]

theorem head_match (v : α → Row ι) (h : Even (Fintype.card β))
    (i : ι) (e : Equiv.Perm α) (he : ∀ a, off i (v a) (-v (e a))) :
    Match (extend (β:=β) v) (.inl i) := by
  apply matched (headPerm e)
  rintro ⟨a,z⟩ (j|j) hj
  · have heq : v a j = -v (e a) j := he a j (by intro h; exact hj (congrArg Sum.inl h))
    change parity z * v a j = -(parity (invert z) * v (e a) j)
    rw [heq,parity_inv h,mul_neg]
  · change sign (z j) = -sign (!(z j))
    simp [sign_flip]

theorem tail_match (v : α → Row ι) (h : Even (Fintype.card β)) (i : β) :
    Match (extend (β:=β) v) (.inr i) := by
  apply matched (tailPerm i)
  rintro ⟨a,z⟩ (j|j) hj
  · change parity z * v a j = -(parity (allBut i z) * v a j)
    rw [parity_tail h,neg_mul,neg_neg]
  · change sign (z j) = -sign (allBut i z j)
    have ht : j ≠ i := fun h => hj (congrArg Sum.inr h)
    simp [allBut,ht,sign_flip]

theorem unmatched (v : α → Row ι) (h : Even (Fintype.card β))
    (a : α) (ha : ∀ b, -v b ≠ v a) :
    ¬ Balanced (extend (β:=β) v) := by
  apply not_balanced (a,fun _ => true)
  rintro ⟨b,z⟩ he
  have hz : z = invert (fun _ => true) := by
    funext j
    have hc := congrFun he (.inr j)
    change -sign (z j) = sign true at hc
    change z j = false
    cases e : z j
    · rfl
    · simp [e,sign] at hc
  subst z
  apply ha b
  funext i
  have hc := congrFun he (.inl i)
  change -(parity (invert (fun _ : β => true)) * v b i) =
    parity (fun _ : β => true) * v a i at hc
  rw [parity_inv h] at hc
  simpa [parity,sign] using hc

theorem build (v : α → Row ι) (h : Even (Fintype.card β))
    (passing : ∀ i, ∃ e : Equiv.Perm α, ∀ a, off i (v a) (-v (e a)))
    (a : α) (fail : ∀ b, -v b ≠ v a) :
    Hidden (extend (β:=β) v) := by
  refine ⟨?_,unmatched v h a fail⟩
  rintro (i|i)
  · obtain ⟨e,he⟩ := passing i
    exact head_match v h i e he
  · exact tail_match v h i

end EndCosts
end