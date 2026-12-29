module

public import RankCompetition.TR05.JetTerminalFlexComplete
public import RankCompetition.TR05.JetTerminalFlexSeeds
public import RankCompetition.TR05.JetTerminalNetAllocate

/-!
Attain the required local dimension with zero or positive residual multiplicity.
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
variable [Fintype I] {D : Net I}

theorem Flexible.rows (H : D.Flexible a b r) (i : I) (o : Fin a) (ho : D.low a i ≤ o.val) :
    ∃ (Q : ↥(D.F i) → Finset (Fin a)) (X : ↥(D.F i) → ℕ → Fin a),
      (∀ s x, x∈Q s → D.low a i ≤ x.val) ∧
      (∀ s s' x, x∈Q s → x∈Q s' → x≠o → s=s') ∧
      (∀ s x, x∉Q s → ∃ p<D.n s.val, X s p=x) := by
  have hc : (∑ s : ↥(D.F i), (a-D.n s.val-1)) + 1 = a-D.low a i := by
    rw [← attach_eq_univ,sum_attach (D.F i) (fun t => a-D.n t-1)]
    change D.cost a i+1=a-D.low a i
    have := H.stage i
    have := H.small i
    unfold low rem
    omega
  obtain ⟨Q,X,_,ht,hv,hg⟩ := allocate (fun s : ↥(D.F i) => D.n s.val)
    (fun _ => H.small _) _ _ ho hc
  exact ⟨Q,X,ht,hv,hg⟩

theorem corner_gain {J : Type} [Fintype J] {j m : ℕ} (W : Space (Fin a) (Fin b))
    (ha : 0<a) (hb : 0<b) (hk : k≤a-j) (hl : L≤b)
    (h : Stock W m (fun x t => a-j ≤ x.val ∨ L ≤ t.val))
    (x : J → Grid (Fin a) (Fin b)) (hx : ∀ l, x l ∈ W)
    (hi : LinearIndependent ℝ (fun l => fun p : Fin k × Fin L =>
      x l (early ha 0 p.1.val, early hb 0 p.2.val))) :
    m + Fintype.card J ≤ finrank ℝ W := by
  refine gain _ h x (fun p : Fin k × Fin L => (early ha 0 p.1.val,early hb 0 p.2.val)) hx ?_ hi
  intro p
  simp only [early,zero_add,Nat.mod_eq_of_lt (by omega : p.1.val<a),
    Nat.mod_eq_of_lt (by omega : p.2.val<b)]
  omega

theorem Flexible.local_trial (H : D.Flexible a b r) (ha : 0<a) (hb : 0<b) (i : I) :
    ∃ z : I → Seed (Fin a) (Fin b),
      finrank ℝ (Board (↥(D.F i)) (Fin a) (D.n i)) + D.charge a b i ≤ finrank ℝ (D.frame i z) := by
  have hs := H.stage i
  have ht := H.small i
  have hN := H.pos i
  have hu : D.n i = a-D.low a i + D.rem a i := by unfold low rem;omega
  have hv : D.low a i < a := by unfold low rem;omega
  have hl : D.gap b i ≤ b := by unfold gap;omega
  by_cases h₀ : D.rem a i=0
  · have hn : D.n i=a-D.low a i := by omega
    obtain ⟨w,o,ho,hm,hx,hi⟩ := flatSeed ha hb (min_le_right (a-D.n (D.f i)) (D.low a i))
      hv hl hn (H.plain i h₀)
    obtain ⟨Q,X,h₁,h₂,h₃⟩ := H.rows i o ho
    obtain ⟨Y,hy⟩ := H.shelf i ha hb w Q
    have he : D.LayoutAt i a Q w o := ⟨h₂,h₁,hm,hx,fun he => False.elim (by omega)⟩
    apply H.complete (Y:=Y) ha hb he h₃
    have hg := corner_gain _ ha hb (min_le_left _ (D.low a i)) hl hy
      (fun p : Fin (D.n i) => line w p.val) (fun p => frozen_radial _ p.isLt) hi
    rw [Fintype.card_fin] at hg
    dsimp only [price,slack]
    rw [h₀,ite_eq_left rfl,mul_zero]
    omega
  have hp : 0<D.rem a i := by omega
  obtain ⟨k,hk,hk',he,hr,hd⟩ := H.lift i hp
  obtain ⟨w,d,o,h₁,h₂,h₃,ho,hm,hx,hi⟩ :=
    moved ha hb hk' hv hl hu hp he (by omega) hr
  obtain ⟨Q,X,h₄,h₅,h₆⟩ := H.rows i o ho
  obtain ⟨Y,hy⟩ := H.shelf i ha hb w Q
  have hz : D.LayoutAt i a Q w o := ⟨h₅,h₄,hm,hx,fun _ x h => h₂ x h⟩
  apply H.complete (Y:=Y) ha hb hz h₆
  have hg := corner_gain _ ha hb hk hl hy (piece w (D.n i) d) (hz.read hp d h₁ h₃) hi
  have hc : Fintype.card (Index (D.n i) (D.rem a i)) = D.n i * D.rem a i + 1 := by
    simp only [Index,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.sub_add_cancel hp,mul_comm (D.rem a i)]
  rw [hc] at hg
  rw [slack,ite_eq_right h₀,add_zero]
  exact hg

end Net

end Terminal

end RankCompetition.TR05.Jet
