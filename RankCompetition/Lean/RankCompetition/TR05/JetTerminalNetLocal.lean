module

public import RankCompetition.TR05.JetTerminalNetCorners
public import RankCompetition.TR05.JetTerminalNetAllocate
public import RankCompetition.TR05.JetTerminalNetHidden
public import RankCompetition.TR05.JetTerminalNetShelf
public import RankCompetition.TR05.JetTerminalNetFill

/-!
All primary rows and the last row can meet their targets in the same local trial.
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
variable [Fintype I] {D : Net I} (H : D.Valid a b r)
include H

theorem Valid.main_trial (i : I) (ha : 0<a) (hb : 0<b) :
    ∃ z : I → Seed (Fin a) (Fin b), front (D.test i z) = ⊤ ∧
      D.baseCost a b i ≤ finrank ℝ (back (D.test i z)) ∧ ∀ s ∉ D.keep i, z s = 0 := by
  let m := a-(D.n i-D.rem a i)
  have he := H.extra i
  have hm := H.left i
  have hu := H.active i
  have hs := H.small i
  have hw : D.width a i ≤ D.n i-D.rem a i := min_le_right ..
  have hm' : D.width a i ≤ m := by unfold m;omega
  have hl : D.margin b i ≤ b := by unfold margin;omega
  have hl' : m<a := by unfold m;omega
  obtain ⟨w,d,o,hd,h₀,h₁,ho,he₀,hx,hi⟩ :=
    hidden ha hb hm' hl' hl (by unfold m;omega : D.n i=(a-m)+D.rem a i)
      hu he (by unfold m;omega) (H.capacity i)
  have hc : (∑ s : ↥(D.F i), (a-D.n s.val-1)) + 1 = a-m := by
    rw [← attach_eq_univ,sum_attach (D.F i) (fun t => a-D.n t-1)]
    change D.cost a i+1=a-m
    unfold m
    unfold rem at hu ⊢
    omega
  obtain ⟨Q,X,_,hhi,hdist,hcover⟩ :=
    allocate (fun s : ↥(D.F i) => D.n s.val) (fun _ => H.small _) _ _ ho hc
  obtain ⟨Y,hY⟩ := H.shelf i ha hb X
  obtain ⟨z,hz,hj,hy,hpass⟩ := H.assign i w (sample (late ha) (late hb) (D.n (D.f i)))
    (fun s => sample (X s) (Y s) (D.n s.val))
  have h := D.base i z
  have hpay := h.receipt Q hcover hy
  have htop (s) (x) (hqx : x ∈ Q s) : upto (dx (z i)) (D.n i-1) x = 0 := by
    rw [hz]
    exact h₀ x (hhi s x hqx)
  have hmark : Marked (D.test i z) Q (z i) o := by
    refine ⟨hpay,hdist,?_,?_,h.arrive hpay htop,fun s p hp => ⟨_,h.initial s p hp,rfl⟩⟩
    · intro s x hqx
      obtain ⟨p,hp,hu⟩ := hx x (hhi _ _ hqx)
      rw [hz]
      exact ⟨p,hp,fun t y hqy => hu y (hhi t y hqy)⟩
    rw [hz]; exact he₀
  refine ⟨z,hmark.full,?_,hpass⟩
  exact h.add_pieces ha hb hpay (H.pos i) htop hu d hd
    (by rw [hz];exact fun l t y hqy => h₁ l y (hhi t y hqy))
    (show D.width a i ≤ a-D.n (D.f i) from min_le_left ..) hl
    (hY h hj hy) (by rw [hz];exact hi)

theorem Valid.local_trial (ha : 0<a) (hb : 0<b) (i : I) :
    ∃ z : I → Seed (Fin a) (Fin b), front (D.test i z) = ⊤ ∧
      finrank ℝ (Board (↥(D.F i)) (Fin a) (D.n i)) + D.bill a b i ≤
        finrank ℝ (D.test i z) := by
  obtain ⟨z,h₀,h₁,h₂⟩ := H.main_trial i ha hb
  obtain ⟨w,hw,_,hd⟩ := fill D i z (D.keep i)ᶜ (fun _ h => mem_compl.mp h)
    (fun s h => h₂ s (mem_compl.mp h)) h₁ (by rw [Fintype.card_fin,Fintype.card_fin];exact H.total i)
  have hf : front (D.test i w) = ⊤ := top_unique (h₀.ge.trans (Submodule.map_mono hd))
  refine ⟨w,hf,?_⟩
  rw [balance,hf,finrank_top]
  exact Nat.add_le_add_left hw _

end Net

end Terminal

end RankCompetition.TR05.Jet
