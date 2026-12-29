module

public import RankCompetition.TR05.JetDuoDouble

/-!
Independent rectangular contributions from a pair of jets with separate destinations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data

variable {D : Data I} {j i : I} {W : Space A B} {z : Key I → Seed A B}
  {x : ℕ → A} {y : ℕ → B} (h : D.View z j W)

variable [Fintype A] [Fintype B]
include h

theorem View.received (hz : D.Chosen z i x y) (hj : D.f i = j) (hp : 0 < D.p i)
    (hx : Distinct x (D.size i)) (hy : Distinct y (D.size i)) :
    Stock W (D.size i + D.first i) (rect x y (D.size i) (D.size i)) := by
  have h₁ : Distinct x (D.p i) := hx.down (Nat.le_add_right ..)
  have h₂ : Distinct y (D.p i) := hy.down (Nat.le_add_right ..)
  have h₃ : Distinct (skip x (D.p i)) (D.l i) := skip_distinct hx
  have h₄ : Distinct (skip y (D.p i)) (D.l i) := skip_distinct hy
  have hp₀ := (h.send (e:=P i) hz.left hj).stock hp h₁ h₂
  have hp' : Stock W (D.p i+(D.p i-1)^2) (rect x y (D.p i) (D.p i)) :=
    hp₀.relax (fun _ _ e => e.1)
  have hl := diag_stock h₃ h₄ (h.diags (e:=Q i) hz.right)
  have hpl := rect_rank h₁ h₄ (fun k hk l hv => (h.outgoing hz hj k hk l hv).1)
  have hlp := rect_rank h₃ h₂ (fun l hv k hk => (h.outgoing hz hj k hk l hv).2)
  have h₅ := hp'.join hpl (fun _ _ u v => skip_off hy u.2 v.2)
  have h₆ := hlp.join hl (fun _ _ u v => skip_off hy u.2 v.2)
  have h₇ := h₅.join h₆ (fun _ _ u v => skip_off hx
    (u.elim (fun f => f.1) (fun f => f.1)) (v.elim (fun f => f.1) (fun f => f.1)))
  rw [show D.size i + D.first i =
      D.p i+(D.p i-1)^2+D.p i*D.l i+(D.l i*D.p i+D.l i) by unfold size first;ring]
  apply h₇.relax
  rintro a b ((⟨u,v⟩|⟨u,v⟩)|(⟨u,v⟩|⟨u,v⟩))
  · exact ⟨head_inside u,head_inside v⟩
  · exact ⟨head_inside u,skip_inside v⟩
  · exact ⟨skip_inside u,head_inside v⟩
  exact ⟨skip_inside u,skip_inside v⟩

theorem View.small (hz : z (Q i) = sample x y (D.l i)) (hj : D.second i = j) (hl : 0 < D.l i)
    (hx : Distinct x (D.l i)) (hy : Distinct y (D.l i)) :
    Stock W (D.l i + D.last i) (rect x y (D.l i) (D.l i)) :=
  ((h.send (e:=Q i) hz hj).stock hl hx hy).relax (fun _ _ e => e.1)

end Data

end Duo

end RankCompetition.TR05.Jet
