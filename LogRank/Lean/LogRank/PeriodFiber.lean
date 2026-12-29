module

public import LogRank.PeriodRead

/-! Many simultaneous translates of a single tuple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


theorem largest [Nonempty B] [DecidableEq B] (f : A → B) :
    ∃ b, Fintype.card A ≤ Fintype.card B * (univ.filter fun a => f a=b).card := by
  let s (b : B) := (univ.filter fun a => f a = b).card
  obtain ⟨b,_,hb⟩ := exists_max_image univ s univ_nonempty
  have hm : Set.MapsTo f (↑(univ : Finset A)) (↑(univ : Finset B)) := fun _ _ => mem_univ _
  refine ⟨b,?_⟩
  rw [← card_univ,card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,card_univ,smul_eq_mul])

variable [AddCommGroup G]

theorem common_tuple {B : Finset G} {d : ℕ} (V : Finset (Fin d → B)) :
    ∃ (U : Finset G) (z : Fin d → G), V.card * Fintype.card G ≤
      Fintype.card G ^ d * U.card ∧
      ∀ t ∈ U, ∃ s ∈ V, ∀ i, t + (s i).val = z i := by
  let F (p : ↥V × G) (i : Fin d) := p.2 + (p.1.val i).val
  obtain ⟨z,hz⟩ := largest F
  let D := univ.filter (fun a => F a = z)
  have hi : Set.InjOn Prod.snd (↑D : Set (↥V × G)) := by
    rintro ⟨s,t⟩ hs ⟨s',t'⟩ hs' (h : t=t')
    subst t'
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have he := ((mem_filter.mp hs).2).trans (mem_filter.mp hs').2.symm
    exact add_left_cancel (show t+(s.val i).val = t+(s'.val i).val from congrFun he i)
  refine ⟨D.image Prod.snd,z,?_,?_⟩
  · rw [card_image_of_injOn hi]
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using hz
  intro t ht
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp ht
  exact ⟨a.val,a.property,fun i => congrFun (mem_filter.mp h).2 i⟩

theorem many_shifts {B : Finset G} {d : ℕ}
    (hb : B.Nonempty) (h : Fintype.card G ≤ t*B.card)
    {V : Finset (Fin d → B)} (hv : Fintype.card (Fin d → B) ≤ 2*V.card) :
    ∃ (U : Finset G) (z : Fin d → G), Fintype.card G ≤ 2 * t^d * U.card ∧
      ∀ u ∈ U, ∃ s ∈ V, ∀ i, u + (s i).val = z i := by
  obtain ⟨U,z,hu,he⟩ := common_tuple V
  refine ⟨U,z,?_,he⟩
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hv
  apply le_of_mul_le_mul_left _ (Nat.pow_pos (card_pos.mpr hb) (n := d))
  calc
    _ ≤ (2*V.card)*Fintype.card G := Nat.mul_le_mul_right _ hv
    _ ≤ 2 * ((Fintype.card G)^d*U.card) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu
    _ ≤ 2 * ((t*B.card)^d*U.card) := by gcongr
    _ = _ := by rw [mul_pow];ring

end LogRank.Periods
