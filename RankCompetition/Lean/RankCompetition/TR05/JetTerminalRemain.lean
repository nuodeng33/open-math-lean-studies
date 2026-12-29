module

public import RankCompetition.TR05.JetTerminalTickets
public import RankCompetition.TR05.JetTerminalPiece

/-!
Every terminal measurement survives after paying for the preceding row.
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
variable {s j v : ℕ} {z y w : Seed (Fin a) B} {M : Desk (Fin a) B N}
   (h : View N s j u v z y w M) {ha : 0<a}
   (hy : ∀ p<s, upto (dx y) p = basisPoint (early ha 0 p))
   (hu : 0<u) (h₀ : ∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1) x = 0)
include h hy hu h₀

theorem View.residual {p : ℕ} (hp : p<N)
    (he : ∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1-p) x = 0) (q : Fin N) :
    Terminal.residual z N p q.val ∈ back M := by
  let t : Fin N := ⟨N-1-q.val,by omega⟩
  have hpay := h.pay hy _ he t
  unfold Terminal.residual
  split
  · let l : Fin N := ⟨N-1-(p+q.val),by omega⟩
    have hv := h.cut hu (N-1-p) t l (by omega) (by unfold t l; simp only;omega)
    have hw := M.sub_mem hv (M.sub_mem hpay (h.pay hy _ h₀ l))
    simp only [pair,stamp,Prod.mk_sub_mk,sub_zero,sub_self] at hw
    exact hw
  rename_i ht
  have hv := h.whole hu (N-1-p) t (by unfold t; simp only;omega)
  have hw := M.sub_mem hv hpay
  simp only [pair,stamp,Prod.mk_sub_mk,sub_zero,sub_self] at hw
  rw [sub_zero]
  exact hw

theorem View.pieces (hN : 0<N) (d : Fin (u-1) → ℕ) (hd : ∀ i, 1 ≤ d i ∧ d i+1 < N)
    (hz : ∀ l, ∀ x : Fin a, s≤x.val → upto (dx z) (N-1-d l) x = 0) (x : Index N u) :
    piece z N d x ∈ back M := by
  match x with
  | none =>
    let t : Fin N := ⟨0,hN⟩
    have hv := h.whole hu (N-1) t (by unfold t; simp only;omega)
    have hw := M.sub_mem hv (h.pay hy _ h₀ t)
    simp only [pair,stamp,Prod.mk_sub_mk,sub_zero,sub_self] at hw
    exact hw
  | some (none,q) => exact h.radial _ (by omega)
  | some (some l,q) => exact h.residual hy hu h₀ (by have := hd l;omega) (hz l) q

end Terminal

end RankCompetition.TR05.Jet
