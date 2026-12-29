module

public import RankCompetition.TR05.JetTerminalNetCover
public import RankCompetition.TR05.JetTerminalPiece

/-!
Zero primary readings leave the terminal measurements visible.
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
variable {D : Net I} {i : I} {z : I → Seed (Fin a) B} {M : D.Room i (Fin a) B}
    {Q : ↥(D.F i) → Finset (Fin a)} (h : D.View i z M)
    (hp₀ : Paid M Q) (h₀ : ∀ s, ∀ x ∈ Q s, upto (dx (z i)) (D.n i-1) x = 0)
include h hp₀ h₀

theorem View.arrive (p : ℕ) (hp : p<D.n i) (q : Fin (D.n i)) :
    (fun _ => stamp (z i) p q) ∈ front M := by
  by_cases e : p+q.val<D.n i
  · exact ⟨_,h.whole p q e,rfl⟩
  let t : Fin (D.n i) := ⟨p+q.val-(D.n i-1),by omega⟩
  have hd : (fun _ => stamp (z i) p q) - (fun _ => stamp (z i) (D.n i-1) t) ∈ front M :=
    ⟨_,h.cut p q t hp (by unfold t; simp only;omega),rfl⟩
  have ht : (fun _ => stamp (z i) (D.n i-1) t) ∈ front M := ⟨_,hp₀.uniform _ h₀ t,rfl⟩
  exact ((front M).sub_mem_iff_left ht).mp hd

theorem View.residual {p : ℕ} (hp : p<(D.n i))
    (he : ∀ s, ∀ x ∈ Q s, upto (dx (z i)) ((D.n i)-1-p) x = 0) (q : Fin (D.n i)) :
    Terminal.residual (z i) (D.n i) p q.val ∈ back M := by
  let t : Fin (D.n i) := ⟨(D.n i)-1-q.val,by omega⟩
  have hpay := hp₀.uniform _ he t
  unfold Terminal.residual
  split
  · let l : Fin (D.n i) := ⟨(D.n i)-1-(p+q.val),by omega⟩
    have hv := h.cut ((D.n i)-1-p) t l (by omega) (by unfold t l; simp only;omega)
    have hw := M.sub_mem hv (M.sub_mem hpay (hp₀.uniform _ h₀ l))
    simp only [joiner,stamp,Prod.mk_sub_mk,sub_zero,sub_self] at hw
    exact hw
  rename_i ht
  have hv := h.whole ((D.n i)-1-p) t (by unfold t; simp only;omega)
  have hw := M.sub_mem hv hpay
  simp only [joiner,stamp,Prod.mk_sub_mk,sub_zero,sub_self] at hw
  rw [sub_zero]
  exact hw

theorem View.pieces (hN : 0<(D.n i)) (d : Fin (u-1) → ℕ) (hd : ∀ l, 1 ≤ d l ∧ d l+1 < (D.n i))
    (hz : ∀ l, ∀ s, ∀ x ∈ Q s, upto (dx (z i)) ((D.n i)-1-d l) x = 0) (x : Index (D.n i) u) :
    piece (z i) (D.n i) d x ∈ back M := by
  match x with
  | none =>
    let t : Fin (D.n i) := ⟨0,hN⟩
    have hv := h.whole ((D.n i)-1) t (by unfold t; simp only;omega)
    have hw := M.sub_mem hv (hp₀.uniform _ h₀ t)
    simp only [joiner,stamp,Prod.mk_sub_mk,sub_zero,sub_self] at hw
    exact hw
  | some (none,q) => exact h.radial i _ (by omega)
  | some (some l,q) => exact h.residual hp₀ h₀ (by have := hd l;omega) (hz l) q

end Net

end Terminal

end RankCompetition.TR05.Jet
