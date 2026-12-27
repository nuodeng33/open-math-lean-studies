import SixthPacketFirstShape
import SixthPacketDeepShape
import Mathlib.SetTheory.Cardinal.Finite

/-! The first weight chart is open at the leading coefficient of w.
Its closed complement contains the zero pair and is treated in the
second chart. Here we count solutions of the full eleven leading rows,
keeping all nine coordinates recovered by the pivots. -/
namespace MF25.ReflectionSixthPacket.RatJet.Sixth
open Solution Solution.Data
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

private theorem two_points {α : Type} (P : α → Prop) (u v : α) (hne : u ≠ v)
    (hp : ∀ z, P z ↔ z=u ∨ z=v) : Nat.card {z // P z}=2 := by
  let f : Bool → {z // P z} := fun b =>
    if b then ⟨u,(hp u).mpr (Or.inl rfl)⟩ else ⟨v,(hp v).mpr (Or.inr rfl)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have hv := congrArg Subtype.val he
      cases a <;> cases b
      · rfl
      · exact (hne hv.symm).elim
      · exact (hne hv).elim
      · rfl
    · rintro ⟨z,hz⟩
      rcases (hp z).mp hz with rfl|rfl
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f hf)]
  exact Nat.card_eq_fintype_card (α:=Bool) |>.trans (by decide)

variable {E : Type} [Field E] [CharZero E]

abbrev OpenSolutions (T : Data) (b : ℕ → E) :=
  {x : T.Solutions b // x.val 13 ≠ 0}

def open_pairs (T : Data) (b : ℕ → E) (h : T.valid E) :
    OpenSolutions T b ≃ {p : E × E // T.reduced (setPair b p) ∧ p.2 ≠ 0} where
  toFun x := ⟨(T.project b h x.val).val,(T.project b h x.val).property,x.property⟩
  invFun p := by
    let u : T.Pairs b := ⟨p.val,p.property.1⟩
    refine ⟨T.insert b h u,?_⟩
    change (T.project b h (T.insert b h u)).val.2 ≠ 0
    have he : T.project b h (T.insert b h u)=u := (T.eliminate b h).apply_symm_apply u
    rw [he]
    exact p.property.2
  left_inv x := Subtype.ext ((T.eliminate b h).symm_apply_apply x.val)
  right_inv p := by
    let u : T.Pairs b := ⟨p.val,p.property.1⟩
    have he : T.project b h (T.insert b h u)=u := (T.eliminate b h).apply_symm_apply u
    apply Subtype.ext
    exact congrArg (fun v : T.Pairs b => v.val) he

theorem first_leading_count (b : ℕ → E) (hb : AlgebraicIndependent ℚ (b ∘ pos)) :
    Nat.card (OpenSolutions First.table b) = 2 := by
  have hl := ell_ne b hb
  rw [Nat.card_congr (open_pairs First.table b (First.table_valid E))]
  apply two_points _ (1320*ell b/29,-24200*ell b/29) (-520*ell b/17,33800*ell b/51)
  · intro he
    have h : 1320*ell b/29= -520*ell b/17 := congrArg Prod.fst he
    apply hl
    linear_combination 493*h/37520
  · rintro ⟨e,w⟩
    let x := setPair b (e,w)
    change ((evalR 42 x First.last1=0 ∧ evalR 42 x First.last3=0) ∧ w≠0) ↔ _
    rw [First.lastP,First.lastQ,show ell x=ell b from rfl,show x 5=e from rfl,show x 13=w from rfl,
      and_assoc,first_complete hl]
    simp only [Prod.mk.injEq]

theorem deep_leading_count (b : ℕ → E) (hb : AlgebraicIndependent ℚ (b ∘ pos)) :
    Nat.card (Deep.table.Solutions b) = 2 := by
  have hl := ell_ne b hb
  let V := evalR 42 b Deep.value4
  have hv : V ≠ 0 := Deep.value_generic b hb
  rw [Nat.card_congr (Deep.two_coordinates b)]
  apply two_points _ (168*V/65,19992*V^2/(4225*ell b)) (168*V/55,-11368*V^2/(3025*ell b))
  · intro he
    have h : 168*V/65=168*V/55 := congrArg Prod.fst he
    apply hv
    linear_combination -715*h/336
  · rintro ⟨e,w⟩
    let x := setPair b (e,w)
    have eq : evalR 42 x Deep.value4=V := by
      unfold V
      rw [Deep.solved_value,Deep.solved_value]
      simp only [Deep.vForm,Form.eval]
      rfl
    change (evalR 42 x Deep.last1=0 ∧ evalR 42 x Deep.last3=0) ↔ _
    rw [Deep.lastP,Deep.lastQ,eq,show ell x=ell b from rfl,show x 5=e from rfl,show x 13=w from rfl,
      second_complete hl]
    simp only [Prod.mk.injEq]

#print axioms first_leading_count
#print axioms deep_leading_count
end
end MF25.ReflectionSixthPacket.RatJet.Sixth
