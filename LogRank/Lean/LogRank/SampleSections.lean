module

public import LogRank.SampleFreeze

/-! A dense set of pairs has many dense sections. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sample

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {C : ℕ}

theorem sum_sections (S : Finset (X × Y)) [DecidableEq (X × Y)] :
    ∑ x, (univ.filter (fun y => (x,y) ∈ S)).card = S.card := by
  classical
  simp only [card_filter]
  rw [← Fintype.sum_prod_type (fun z : X × Y => if z ∈ S then (1:ℕ) else 0),
    sum_boole]
  simp

theorem many_sections [Nonempty Y] (S : Finset (X × Y)) (P : X → Y → Prop)
    (hc : Fintype.card X*Fintype.card Y ≤ C*S.card) (hp : ∀ v ∈ S, P v.1 v.2) :
    ∃ U : Finset X, Fintype.card X ≤ 2*C*U.card ∧
      ∀ x ∈ U, ∃ V : Finset Y, Fintype.card Y ≤ 2*C*V.card ∧ ∀ y ∈ V, P x y := by
  classical
  let V (x : X) := univ.filter fun y => (x,y) ∈ S
  let U := univ.filter fun x => Fintype.card Y ≤ 2*C*(V x).card
  refine ⟨U,?_,fun x hx => ⟨V x,(mem_filter.mp hx).2,fun y hy =>
    hp _ (mem_filter.mp hy).2⟩⟩
  have hl : 2*C*S.card ≤ 2*C*U.card*Fintype.card Y + Fintype.card X*Fintype.card Y := by
    have hh : ∑ x, (V x).card = S.card := sum_sections S
    rw [← hh,mul_sum]
    rw [← sum_filter_add_sum_filter_not _ (fun x => Fintype.card Y ≤ 2*C*(V x).card)]
    apply Nat.add_le_add
    · have ht : ∑ x ∈ U, 2*C*(V x).card ≤ ∑ _ ∈ U, 2*C*Fintype.card Y :=
        sum_le_sum fun x _ => Nat.mul_le_mul_left _ (card_le_univ _)
      rw [sum_const,smul_eq_mul] at ht
      exact ht.trans_eq (by ring)
    refine le_trans (sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2) ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  rw [mul_assoc 2 C] at hl
  exact Nat.le_of_mul_le_mul_right (by omega) (Fintype.card_pos (α := Y))

theorem product_lower {n D : ℕ} (hn : 0 < n) (A : Finset X)
    (S : Finset (Fin n → X))
    (hs : Fintype.card X ^ n ≤ C*S.card) (hc : C ≤ D^n)
    (ha : ∀ v ∈ S, ∀ i, v i ∈ A) :
    Fintype.card X ≤ D*A.card := by
  let w (v : ↥S) (i : Fin n) : ↥A := ⟨v.val i,ha v.val v.property i⟩
  have hi : Function.Injective w := by
    intro x y h
    exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i)))
  have hw := Fintype.card_le_of_injective w hi
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe] at hw
  have ht := hs.trans (Nat.mul_le_mul hc hw)
  rw [← mul_pow] at ht
  exact le_of_not_gt (fun h => ht.not_gt (Nat.pow_lt_pow_left h hn.ne'))

theorem positions {r n : ℕ} (W : Finset (Fin r)) (hp : W.card + n ≤ r) :
    ∃ e : Fin n ↪ Fin r, ∀ i, e i ∉ W := by
  have hw : Fintype.card (Fin n) ≤ Fintype.card ↥(Wᶜ) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hw
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => mem_compl.mp (e i).property⟩

end LogRank.Sample
