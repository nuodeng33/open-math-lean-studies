import PairsBoxes
import Mathlib.Data.Finset.Union

noncomputable section
namespace RootBudget
variable {K : Type} [Field K] {s : Polynomial K} {n m k r : ℕ}
variable {ι : Type} [Fintype ι]
open Polynomial Finset

variable {B : Type} {S : B → Word ι → Prop}

open scoped Classical in
def accepted (S : B → Word ι → Prop) (b : B) := univ.filter (S b)

theorem membership (b : B) (w : Word ι) :
    w ∈ accepted S b ↔ S b w := by
  classical
  simp [accepted]

theorem wordsCount (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Word ι) = 2^Fintype.card ι := by
  simp [Word]

theorem perStrategy (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hl : lowerData (2*m+1) s m k S) (b : B) : (accepted S b).card ≤ 2^k := by
  classical
  obtain ⟨p,hp⟩ := hl b
  by_cases h : (accepted S b).Nonempty
  · obtain ⟨w,hw⟩ := h
    have hj := rich_bound hs (hp w ((membership b w).mp hw))
    let f : ↥(accepted S b) → Word ↥(rich p) := fun v i => v.val i.val
    have hf : Function.Injective f := by
      intro v z he
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ rich p
      · exact congrFun he ⟨i,hi⟩
      · exact outsideAgree hs hm (hp _ ((membership b _).mp v.property))
          (hp _ ((membership b _).mp z.property)) i hi
    have hr := Fintype.card_le_of_injective _ hf
    rw [Fintype.card_coe,wordsCount,Fintype.card_coe] at hr
    exact hr.trans (Nat.pow_le_pow_right (by decide) hj)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

def Covers (S : B → Word ι → Prop) (T : Finset B) := ∀ v, ∃ b ∈ T, S b v

theorem coverLower (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hl : lowerData (2*m+1) s m k S) (hk : k ≤ Fintype.card ι)
    {T : Finset B} (ht : Covers S T) : 2^(Fintype.card ι-k) ≤ T.card := by
  classical
  have he : univ ⊆ T.biUnion (accepted S) := by
    intro v _
    obtain ⟨b,hb,hv⟩ := ht v
    exact mem_biUnion.mpr ⟨b,hb,(membership _ _).mpr hv⟩
  have hc := (card_le_card he).trans ((card_biUnion_le).trans
    (sum_le_sum (s:=T) (fun i _ => perStrategy hs hm hl i)))
  rw [card_univ,wordsCount,sum_const,smul_eq_mul] at hc
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rwa [←pow_add,Nat.sub_add_cancel hk]


end RootBudget
