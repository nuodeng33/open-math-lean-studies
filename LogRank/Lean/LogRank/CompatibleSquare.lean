module

public import LogRank.WordCompetition

/-! A large class of rows sharing one total prediction yields a
monochromatic rectangle. Marked entries of another row in the class
may lie in completely different columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {g m k : ℕ} {P : X → Fin g → Bool → Prop} {S : Finset X}

theorem large_class (hk : 0 < k) (hh : loss P S k ≤ 0) (hs : k*m < S.card) :
    ∃ (w : Fin g → Bool) (U : Finset X), U ⊆ S ∧ m < U.card ∧
      ∀ x ∈ U, extendsAt P w x := by
  classical
  obtain ⟨T,hn,ht,he⟩ := (menu_criterion hk le_rfl zero_lt_one).mp hh
  let R w := S.filter (extendsAt P w)
  obtain ⟨w,hw,hm⟩ := exists_max_image T (fun a => (R a).card) hn
  have hu : S ⊆ T.biUnion R := by
    intro x hx
    obtain ⟨a,ha,hv⟩ := he x hx
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,hv⟩⟩
  refine ⟨w,R w,filter_subset _ _,?_,fun x hx => (mem_filter.mp hx).2⟩
  have hl := (card_le_card hu).trans (card_biUnion_le_card_mul T R (R w).card hm)
  by_contra! hc
  exact hs.not_ge (hl.trans (Nat.mul_le_mul ht hc))

variable {f : X → Fin g → Bool} {Q : X → Fin g → Prop}

open scoped Classical in
def marks (f : X → Fin g → Bool) (Q : X → Fin g → Prop) (x : X) :=
  univ.filter fun i => f x i = true ∧ Q x i

theorem word_square (hk : 0 < k) (hh : loss (spec f Q) S k ≤ 0) (hs : k*m < S.card)
    (hm : ∀ x ∈ S, m ≤ (marks f Q x).card) : Grid.HasSquare f m := by
  classical
  obtain ⟨w,U,hU,hu,hw⟩ := large_class hk hh hs
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hu)
  let V := marks f Q x
  have hj : Fintype.card (Fin m) ≤ Fintype.card ↥U := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hu.le
  have hl : Fintype.card (Fin m) ≤ Fintype.card ↥V := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hm x (hU hx)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le hj
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le hl
  refine ⟨true,l.trans ⟨Subtype.val,Subtype.val_injective⟩,r.trans
    ⟨Subtype.val,Subtype.val_injective⟩,fun i j => ?_⟩
  change f (l i).val (r j).val = true
  have hv := (mem_filter.mp (r j).property).2
  have he := hw x hx (r j).val true ⟨hv.1,fun _ => hv.2⟩
  cases hy : f (l i).val (r j).val
  · have hz := hw _ (l i).property (r j).val false ⟨hy,by simp⟩
    exact Bool.noConfusion (hz.symm.trans he)
  rfl

theorem rich_rows
    (he : m*Fintype.card X + k*m*g < ∑ x, (marks f Q x).card) :
    ∃ S : Finset X, k*m < S.card ∧ ∀ x ∈ S, m ≤ (marks f Q x).card := by
  let S := univ.filter fun x => m ≤ (marks f Q x).card
  refine ⟨S,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hu (x) : (marks f Q x).card ≤ m + if m ≤ (marks f Q x).card then g else 0 := by
    have hh : (marks f Q x).card ≤ g := (card_le_univ _).trans_eq (Fintype.card_fin _)
    split <;> omega
  have hh := sum_le_sum (s := univ) (fun i _ => hu i)
  rw [sum_add_distrib,sum_const,card_univ,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm (Fintype.card X)] at hh
  by_contra! ht
  exact he.not_ge (hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right g ht) _))

theorem mask_density {n d : ℕ} {c : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (hr : ∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c)
    (he : m*Fintype.card X + budget (Fintype.card Z) d g*m*g < ∑ x, (marks f Q x).card) :
    Grid.HasSquare f m := by
  obtain ⟨S,hs,hm⟩ := rich_rows he
  exact word_square (price_pos _ _) (compatible_price ht hd hr hn hc S).le hs hm

end LogRank.Angle
