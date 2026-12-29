module

public import RankCompetition.TR05.JetTerminalFlexSelect
public import RankCompetition.TR05.JetTerminalFlexAppend
public import RankCompetition.TR05.JetTerminalFlexCollect
public import RankCompetition.TR05.JetTerminalFlexShelf

/-!
Preserve all requested readings while extending by the unused radial paths.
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

variable [Fintype I] {D : Net I} {i : I}

theorem outside_high (ha : 0<a) {m : ℕ} (hm : m<a)
    {x : Fin a} (hx : a-m ≤ x.val) :
    ∃ p<m, late ha p = x := by
  refine ⟨a-1-x.val,by omega,?_⟩
  apply Fin.ext
  simp only [late]
  omega

theorem Flexible.allowed (H : D.Flexible a b r) (ha : 0<a) (hb : 0<b)
    {Q : ↥(D.F i) → Finset (Fin a)} {Y : ↥(D.inputs i) → ℕ → Fin b}
    {w : Seed (Fin a) (Fin b)} {o : Fin a} (hm : D.LayoutAt i a Q w o)
    (s : I) (hs : s∈(D.busy i)ᶜ) :
    needs Q s = ∅ ∨ ∀ x∉needs Q s, ∀ t,
      unitCell x t ∈ D.frozen i a w (sample (late ha) (late hb) (D.n (D.f i))) Y Q := by
  by_cases he : s∈D.F i
  · right
    have hh : a-D.n (D.f i) ≤ D.low a i := by
      rcases H.free i with h|h
      · exact False.elim (mem_compl.mp hs (mem_insert_of_mem (mem_insert_of_mem (h he))))
      exact h
    intro x hx t
    rw [needs,dite_eq_left he,mem_compl,not_not] at hx
    obtain ⟨p,hp,rfl⟩ := outside_high ha (H.small _) (hh.trans (hm.low _ _ hx))
    have h := D.frozen_ownX i (w:=w) (Q:=Q) (Y:=Y)
      (v:=sample (late ha) (late hb) (D.n (D.f i))) a p hp (basisPoint t)
    rwa [read_x _ _ hp,at_cell] at h
  exact Or.inl (by simp [needs,he])

theorem Flexible.complete (H : D.Flexible a b r) (ha : 0<a) (hb : 0<b)
    {Q : ↥(D.F i) → Finset (Fin a)} {Y : ↥(D.inputs i) → ℕ → Fin b}
    {w : Seed (Fin a) (Fin b)} {o : Fin a} {X : ↥(D.F i) → ℕ → Fin a}
    (hm : D.LayoutAt i a Q w o) (hx : ∀ s x, x∉Q s → ∃ p<D.n s.val, X s p=x)
    (hs : D.price a b i + D.slack a i ≤ finrank ℝ
      (D.frozen i a w (sample (late ha) (late hb) (D.n (D.f i))) Y Q)) :
    ∃ z : I → Seed (Fin a) (Fin b),
      finrank ℝ (Board (↥(D.F i)) (Fin a) (D.n i)) + D.charge a b i ≤ finrank ℝ (D.frame i z) := by
  have hw : D.price a b i + D.slack a i + ∑ j∈(D.busy i)ᶜ, D.n j ≤
      Fintype.card (Fin a) * Fintype.card (Fin b) := by
    rw [Fintype.card_fin,Fintype.card_fin,add_right_comm]
    exact H.total i
  let v := sample (late ha) (late hb) (D.n (D.f i))
  obtain ⟨t,ht,hr⟩ := many_passive (D.frozen i a w v Y Q) D.n (D.busy i)ᶜ (needs Q)
    (fun s _ => needs_size hx s) (H.allowed ha hb hm) hs hw
  obtain ⟨z,hz,he⟩ := H.select (w:=w) (v:=v) (Y:=Y) hx ht
  have hj := hr (back (D.extra i a z)) (fun _ h => h z hz) (fun s h p hp => by
    rw [← he s h]; exact (D.extra_read i a z).radial s p hp)
  have ht' := D.extra_le i a z
  rw [balance,hm.full hz,finrank_top] at ht'
  refine ⟨z,?_⟩
  unfold charge
  omega

end Net

end Terminal

end RankCompetition.TR05.Jet
