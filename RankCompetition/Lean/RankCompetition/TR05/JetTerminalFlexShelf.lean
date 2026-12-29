module

public import RankCompetition.TR05.JetTerminalFlexFixed
public import RankCompetition.TR05.JetCircuitSeparation

/-!
Choose disjoint right axes for the incoming sources irrespective of the outgoing set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
private theorem columns_in {I B : Type} [Fintype I] (D : Net I) (i : I) (y : ℕ → B) :
    ∃ Y : ↥(D.inputs i) → ℕ → B, ∀ q < ∑ s ∈ D.inputs i, D.n s,
      ∃ s : ↥(D.inputs i), ∃ k < D.n s.val, Y s k = y q := by
  have hc : Fintype.card (Σ s : ↥(D.inputs i), Fin (D.n s.val)) = ∑ s ∈ D.inputs i, D.n s := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    simpa only [attach_eq_univ] using sum_attach (D.inputs i) D.n
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun s k => if hk : k < D.n s.val then y (e ⟨s,⟨k,hk⟩⟩).val else y 0, ?_⟩
  intro q hq
  obtain ⟨⟨s,k⟩,he⟩ := e.surjective ⟨q,hq⟩
  refine ⟨s,k.val,k.isLt,?_⟩
  simp only [dite_eq_left k.isLt]
  exact congrArg y (congrArg Fin.val he)

variable {I : Type} [Fintype I] {D : Net I} {a b r : ℕ}

theorem Flexible.shelf (H : D.Flexible a b r) (i : I) (ha : 0 < a) (hb : 0 < b)
    (w : Seed (Fin a) (Fin b)) (Q : ↥(D.F i) → Finset (Fin a)) :
    ∃ Y : ↥(D.inputs i) → ℕ → Fin b,
      let v := sample (late ha) (late hb) (D.n (D.f i))
      Stock (D.frozen i a w v Y Q) ((a*b-(a-D.n (D.f i))*(b-D.n (D.f i))) +
        (a-D.n (D.f i))*D.slots i)
        (fun x t => a-D.n (D.f i) ≤ x.val ∨ D.gap b i ≤ t.val) := by
  have hj := H.small (D.f i)
  have hl : D.gap b i + (∑ s ∈ D.inputs i, D.n s) + D.n (D.f i) = b := by
    have : D.n (D.f i)+(∑ s ∈ D.inputs i, D.n s) ≤ b := H.room i
    unfold gap slots
    omega
  obtain ⟨Y,hY⟩ := columns_in D i (early hb (D.gap b i))
  refine ⟨Y,?_⟩
  let v := sample (late ha) (late hb) (D.n (D.f i))
  let W := D.frozen i a w v Y Q
  have h₀ : Stock W (Fintype.card (Fin a)*Fintype.card (Fin b) -
      (Fintype.card (Fin a)-D.n (D.f i))*(Fintype.card (Fin b)-D.n (D.f i)))
      (axes (late ha) (late hb) (D.n (D.f i))) := by
    apply axes_stock (late_distinct hj.le) (late_distinct (by omega))
    · intro p hp t
      have he := D.frozen_ownX (w:=w) (v:=v) (Y:=Y) (Q:=Q) i a p hp (basisPoint t)
      rw [show v=sample (late ha) (late hb) (D.n (D.f i)) from rfl,read_x _ _ hp,at_cell] at he
      exact he
    intro q hq x
    have he := D.frozen_ownY (w:=w) (v:=v) (Y:=Y) (Q:=Q) i a q hq (basisPoint x)
    rw [show v=sample (late ha) (late hb) (D.n (D.f i)) from rfl,read_y _ _ hq,at_cell] at he
    exact he
  rw [Fintype.card_fin,Fintype.card_fin] at h₀
  have h₁ : Stock W ((a-D.n (D.f i))*(∑ s ∈ D.inputs i, D.n s))
      (rect (early ha 0) (early hb (D.gap b i)) (a-D.n (D.f i)) (∑ s ∈ D.inputs i, D.n s)) := by
    apply rect_rank (early_distinct (by omega)) (early_distinct (by omega))
    intro p _ q hq
    obtain ⟨s,k,hk,he⟩ := hY q hq
    have hs := D.frozen_spread (w:=w) (v:=v) (Y:=Y) (Q:=Q) i a s k hk (basisPoint (early ha 0 p))
    rw [he,at_cell] at hs
    exact hs
  refine (h₀.join h₁ ?_).relax ?_
  · intro x t hx ht
    rcases hx with hleft | hright
    · exact opposite (by omega) ht.1 hleft
    exact opposite (by omega) ht.2 hright
  rintro x t ((⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨_,p,hp,rfl⟩)
  · left
    dsimp only [late]
    omega
  · right
    dsimp only [late]
    omega
  · right
    dsimp only [early]
    rw [Nat.mod_eq_of_lt (by omega : D.gap b i+p < b)]
    omega

end Net

end Terminal

end RankCompetition.TR05.Jet
