module

public import LogRank.ChoiceCore
public import LogRank.JointAddressFibers

/-! Every dense fiber has at least five large projections. A fourth small
projection would force a strict loss of four coordinate budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset
open scoped Classical
variable {X A : Type} [Fintype A] {b c : ℕ}

def proj (R : Finset (Input X A)) (x : Fin 3 → X) (i : Branch) : Finset A :=
  (JointAddress.sectionAt R x).image (fun z => z i)

private theorem projected (R : Finset (Input X A)) (x : Fin 3 → X) :
    (JointAddress.sectionAt R x).card ≤ ∏ i, (proj R x i).card := by
  let f (z : JointAddress.sectionAt R x) (i : Branch) : proj R x i :=
    ⟨z.val i,mem_image_of_mem _ z.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  simpa only [Fintype.card_pi,Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem strict_product {f : Branch → ℕ} {n : ℕ} (hn : 0 < n)
    (hf : ∀ i, f i ≤ n) {i : Branch} (hi : f i < n) :
    (∏ j, f j) < n ^ Fintype.card Branch := by
  have h : (∏ j ∈ univ.erase i, f j) ≤ ∏ _j ∈ univ.erase i, n :=
    Finset.prod_le_prod fun j _ => hf j
  have hp : 0 < ∏ _j ∈ univ.erase i, n := by rw [prod_const]; exact pow_pos hn _
  have hs := (Nat.mul_le_mul_right (f i) h).trans_lt (Nat.mul_lt_mul_of_pos_left hi hp)
  rwa [prod_erase_mul _ _ (mem_univ i),prod_erase_mul _ _ (mem_univ i),
    prod_const,card_univ] at hs

theorem fiber_large [Nonempty A] {R : Finset (Input X A)} {x : Fin 3 → X}
    (hb : b+1 ≤ 4*c)
    (hx : Fintype.card (Branch → A) ≤ 2^(b+1) * (JointAddress.sectionAt R x).card) :
    5 ≤ (univ.filter fun i : Branch => Fintype.card A ≤ 2^c * (proj R x i).card).card := by
  let T := univ.filter fun i : Branch => Fintype.card A ≤ 2^c * (proj R x i).card
  let B := Tᶜ
  change 5 ≤ T.card
  by_contra! h
  have hc : 4 ≤ B.card := by
    have he : B.card + T.card = 8 :=
      (card_compl_add_card T).trans (by simp [Branch])
    omega
  let w := fun i => if i ∈ B then 2^c else (1:ℕ)
  have hw : (∏ i, w i) = (2^c)^B.card := by
    unfold w
    rw [← prod_filter,show univ.filter (fun i => i ∈ B) = B by ext; simp,prod_const]
  have hs (i : Branch) (hi : i ∈ B) : w i * (proj R x i).card < Fintype.card A := by
    have hn : i ∉ T := mem_compl.mp hi
    rw [show w i = 2^c from ite_eq_left hi]
    exact lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨mem_univ _,hl⟩)
  have hu (i : Branch) : w i * (proj R x i).card ≤ Fintype.card A := by
    by_cases hi : i ∈ B
    · exact (hs i hi).le
    rw [show w i = 1 from ite_eq_right hi,one_mul]
    exact card_le_univ _
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
  have ht := strict_product Fintype.card_pos hu (hs i hi)
  rw [prod_mul_distrib,hw,← pow_mul,← Fintype.card_fun] at ht
  have hp : b+1 ≤ c*B.card := hb.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hc)
  exact ht.not_ge (hx.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hp)
    (projected R x)))

end LogRank.ChoiceTree
