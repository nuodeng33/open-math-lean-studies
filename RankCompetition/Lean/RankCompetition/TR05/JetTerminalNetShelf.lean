module

public import RankCompetition.TR05.JetTerminalNetView
public import RankCompetition.TR05.JetCircuitSeparation

/-!
Place the receiver at the far end of each axis and allocate the preceding
columns to all primary sources. The lower rectangle remains available.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit

private theorem allocate_columns {I B : Type} (D : Net I) (i : I) (y : ℕ → B) :
    ∃ Y : ↥(D.F i) → ℕ → B, ∀ q < ∑ s ∈ D.F i, D.n s,
      ∃ s : ↥(D.F i), ∃ k < D.n s.val, Y s k = y q := by
  have hc : Fintype.card (Σ s : ↥(D.F i), Fin (D.n s.val)) = ∑ s ∈ D.F i, D.n s := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    simpa only [attach_eq_univ] using sum_attach (D.F i) D.n
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun s k => if hk : k < D.n s.val then y (e ⟨s,⟨k,hk⟩⟩).val else y 0, ?_⟩
  intro q hq
  obtain ⟨⟨s,k⟩,he⟩ := e.surjective ⟨q,hq⟩
  refine ⟨s,k.val,k.isLt,?_⟩
  simp only [dite_eq_left k.isLt]
  exact congrArg y (congrArg Fin.val he)

variable {I : Type} [Fintype I] {D : Net I} {a b r : ℕ}

theorem Valid.shelf (H : D.Valid a b r) (i : I) (ha : 0 < a) (hb : 0 < b)
    (X : ↥(D.F i) → ℕ → Fin a) :
    ∃ Y : ↥(D.F i) → ℕ → Fin b, ∀ {z : I → Seed (Fin a) (Fin b)}
      {M : D.Room i (Fin a) (Fin b)}, D.View i z M →
      z (D.f i) = sample (late ha) (late hb) (D.n (D.f i)) →
      (∀ s : ↥(D.F i), z s.val = sample (X s) (Y s) (D.n s.val)) →
      Stock (back M) ((a*b-(a-D.n (D.f i))*(b-D.n (D.f i))) +
        (a-D.n (D.f i))*(∑ s ∈ D.F i, D.n s))
        (fun x t => a-D.n (D.f i) ≤ x.val ∨ D.margin b i ≤ t.val) := by
  have hj := H.small (D.f i)
  have hl : D.margin b i + (∑ s ∈ D.F i, D.n s) + D.n (D.f i) = b := by
    have := H.slots i
    unfold margin
    omega
  obtain ⟨Y,hY⟩ := allocate_columns D i (early hb (D.margin b i))
  refine ⟨Y,?_⟩
  intro z M h ho hz
  have h₀ : Stock (back M) (Fintype.card (Fin a)*Fintype.card (Fin b) -
      (Fintype.card (Fin a)-D.n (D.f i))*(Fintype.card (Fin b)-D.n (D.f i)))
      (axes (late ha) (late hb) (D.n (D.f i))) := by
    apply axes_stock (late_distinct hj.le) (late_distinct (by omega))
    · intro p hp t
      have he := h.ownX p hp (basisPoint t)
      rw [ho,read_x _ _ hp,at_cell] at he
      exact he
    intro q hq x
    have he := h.ownY q hq (basisPoint x)
    rw [ho,read_y _ _ hq,at_cell] at he
    exact he
  rw [Fintype.card_fin,Fintype.card_fin] at h₀
  have h₁ : Stock (back M) ((a-D.n (D.f i))*(∑ s ∈ D.F i, D.n s))
      (rect (early ha 0) (early hb (D.margin b i)) (a-D.n (D.f i)) (∑ s ∈ D.F i, D.n s)) := by
    apply rect_rank (early_distinct (by omega)) (early_distinct (by omega))
    intro p _ q hq
    obtain ⟨s,k,hk,he⟩ := hY q hq
    have hs := h.spread s.val s.property k hk (basisPoint (early ha 0 p))
    rw [hz s,read_y _ _ hk,he,at_cell] at hs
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
    rw [Nat.mod_eq_of_lt (by omega : D.margin b i+p < b)]
    omega

end RankCompetition.TR05.Jet.Terminal.Net
