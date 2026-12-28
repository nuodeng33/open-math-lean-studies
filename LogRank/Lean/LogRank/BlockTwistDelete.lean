module

public import LogRank.BlockTwistCover

/-! A bound for arbitrary row and column restrictions, in terms of the
number of input labels for which all four diagonal entries are retained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
open scoped Classical
variable {n m : ℕ}

def intact (U V : Finset (TwistInput n)) : Finset (Square n) :=
  (Uᶜ.image Prod.fst ∪ Vᶜ.image Prod.fst)ᶜ

theorem intact_card (U V : Finset (TwistInput n)) :
    U.card+V.card-3*Fintype.card (Square n) ≤ (intact U V).card := by
  have h₁ := card_compl_add_card U
  have h₂ := card_compl_add_card V
  have h₃ := card_compl_add_card (Uᶜ.image Prod.fst ∪ Vᶜ.image Prod.fst)
  have h₄ := (card_union_le (Uᶜ.image Prod.fst) (Vᶜ.image Prod.fst)).trans
    (Nat.add_le_add card_image_le card_image_le)
  have he : Fintype.card (TwistInput n) = Fintype.card (Square n) * 2 := by
    unfold TwistInput
    rw [Fintype.card_prod,Fintype.card_bool]
  unfold intact
  omega

theorem intact_pair (U V : Finset (TwistInput n)) (x : ↥(intact U V)) (s : Bool) :
    (x.val,s) ∈ U ∧ (x.val,s) ∈ V := by
  have hx := mem_compl.mp x.property
  constructor
  · by_contra h
    exact hx (mem_union_left _ (mem_image.mpr ⟨(x.val,s),mem_compl.mpr h,rfl⟩))
  by_contra h
  exact hx (mem_union_right _ (mem_image.mpr ⟨(x.val,s),mem_compl.mpr h,rfl⟩))

theorem expensive_intact (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (c : Bool) {k : ℕ} (U V : Finset (TwistInput n))
    (hc : Covers (fun x : ↥U => fun y : ↥V => twist B u v x.val y.val) c k) :
    2^(m*m)*(intact U V).card ≤ 8*k*Fintype.card (Square n) := by
  let a (x : ↥(intact U V) × Bool) : ↥U := ⟨(x.1.val,x.2),(intact_pair U V x.1 x.2).1⟩
  let b (x : ↥(intact U V) × Bool) : ↥V := ⟨(x.1.val,x.2),(intact_pair U V x.1 x.2).2⟩
  rw [← Fintype.card_coe]
  exact expensive_core B hn hm u v c (fun x : ↥(intact U V) => x.val)
    Subtype.val_injective (hc.pullInputs a b)

theorem expensive_deleted (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (c : Bool) {k : ℕ} (U V : Finset (TwistInput n))
    (hc : Covers (fun x : ↥U => fun y : ↥V => twist B u v x.val y.val) c k) :
    2^(m*m)*(U.card+V.card-3*Fintype.card (Square n)) ≤ 8*k*Fintype.card (Square n) :=
  (Nat.mul_le_mul_left _ (intact_card U V)).trans (expensive_intact B hn hm u v c U V hc)

theorem expensive_density (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (c : Bool) {k D : ℕ} (U V : Finset (TwistInput n))
    (hd : (3*D+1)*Fintype.card (Square n) ≤ D*(U.card+V.card))
    (hc : Covers (fun x : ↥U => fun y : ↥V => twist B u v x.val y.val) c k) :
    2^(m*m) ≤ 8*k*D := by
  let r := Fintype.card (Square n)
  have h₀ : r ≤ D*(U.card+V.card-3*r) := by
    rw [Nat.mul_sub,show D*(3*r) = 3*D*r by ring]
    change (3*D+1)*r ≤ _ at hd
    rw [Nat.add_mul, one_mul] at hd
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r from Fintype.card_pos)
  apply (Nat.mul_le_mul_left _ h₀).trans
  rw [Nat.mul_left_comm, show 8*k*D*r = D*(8*k*r) by ring]
  exact Nat.mul_le_mul_left D (expensive_deleted B hn hm u v c U V hc)

end LogRank.BlockLift
