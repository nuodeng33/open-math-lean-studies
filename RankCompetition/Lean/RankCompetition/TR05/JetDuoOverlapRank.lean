module

public import RankCompetition.TR05.JetDuoTranspose

/-!
The delayed jet can share the first receiver's two axes without destroying its diagonal pivots.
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
variable {v p l k : ℕ} {ha : 0 < a} {hb : 0 < b}

theorem avoid (hab : a ≤ b) (w : v+p+k ≤ a)
    (x : Fin a) (y : Fin b) (h : shell (early ha v) (early hb v) p l x y)
    (e : rect (late ha) (late hb) k k x y) : False :=
  h.2.elim (fun u => opposite (by omega) u e.1) (fun u => opposite (by omega) u e.2)

theorem unused (hab : a ≤ b) (hw : v+(p+l) ≤ a) (h : v+p+k+1 ≤ a)
    (u : ℕ) (hu : u < l) :
    ¬((axes (early ha 0) (early hb 0) v (skip (early ha v) p 0) (skip (early hb v) p u) ∨
       shell (early ha v) (early hb v) p l (skip (early ha v) p 0) (skip (early hb v) p u)) ∨
      rect (late ha) (late hb) k k (skip (early ha v) p 0) (skip (early hb v) p u)) := by
  have hx : band (skip (early ha v) p) l (skip (early ha v) p 0) := ⟨0,by omega,rfl⟩
  have hy : band (skip (early hb v) p) l (skip (early hb v) p u) := ⟨u,hu,rfl⟩
  rintro ((he | he) | he)
  · exact own_main hab hw _ _ he ⟨skip_inside hx,skip_inside hy⟩
  · exact he.2.elim (fun e => skip_off (early_distinct hw) e hx)
      (fun e => skip_off (early_distinct (hw.trans hab)) e hy)
  exact opposite (p:=p+1) (by omega) ⟨p,by omega,rfl⟩ he.1

theorem unused_end (hab : a ≤ b) (hw : v+(p+l) ≤ a) (h : v+p+k+1 ≤ b)
    (u : ℕ) (hu : u < l) :
    ¬((axes (early ha 0) (early hb 0) v (skip (early ha v) p u) (skip (early hb v) p 0) ∨
       shell (early ha v) (early hb v) p l (skip (early ha v) p u) (skip (early hb v) p 0)) ∨
      rect (late ha) (late hb) k k (skip (early ha v) p u) (skip (early hb v) p 0)) := by
  have hx : band (skip (early ha v) p) l (skip (early ha v) p u) := ⟨u,hu,rfl⟩
  have hy : band (skip (early hb v) p) l (skip (early hb v) p 0) := ⟨0,by omega,rfl⟩
  rintro ((he | he) | he)
  · exact own_main hab hw _ _ he ⟨skip_inside hx,skip_inside hy⟩
  · exact he.2.elim (fun e => skip_off (early_distinct hw) e hx)
      (fun e => skip_off (early_distinct (hw.trans hab)) e hy)
  exact opposite (p:=p+1) (by omega) ⟨p,by omega,rfl⟩ he.2

variable {D : Data I} {z : Key I → Seed (Fin a) (Fin b)}

theorem active_overlap (hab : a ≤ b) {i j k : I}
    (hf : D.f i = j) (hj : j = D.second k) (hp : 0 < D.p i) (hl : 0 < D.l k)
    (hw : D.size j + D.size i ≤ a) (ht : D.size j + D.p i + D.l k + 1 ≤ a + if a < b then 1 else 0)
    (hz : D.Chosen z j (early ha 0) (early hb 0))
    (hx : D.Chosen z i (early ha (D.size j)) (early hb (D.size j)))
    (hy : z (Q k) = sample (late ha) (late hb) (D.l k)) :
    D.used a b j + (D.size i + D.first i) + (D.l k + D.last k) ≤ finrank ℝ (D.least z j) := by
  have h₅ : D.size j + D.p i + D.l k ≤ a := by split at ht <;> omega
  have h₆ : D.size j + D.p i + D.l k + 1 ≤ b := by split at ht <;> omega
  have h := D.smallest z j
  have h₀ := axes_stock (early_distinct (ha:=ha) (o:=0) (p:=D.size j) (by omega))
    (early_distinct (ha:=hb) (o:=0) (p:=D.size j) (by omega))
    (h.ownX hz) (h.ownY hz)
  rw [Fintype.card_fin,Fintype.card_fin] at h₀
  have he := early_distinct (ha:=ha) hw
  have he' := early_distinct (ha:=hb) (hw.trans hab)
  have h₁ := h.shell_rank hx hf hp he he'
  have h₂ := h.small hy hj.symm hl (late_distinct (by omega)) (late_distinct (by omega))
  have h₃ := h₀.join h₁ (fun x y g e => own_main hab hw x y g e.1)
  have h₄ := h₃.join h₂ (fun x y g e => g.elim
    (fun u => own_side hab (by omega) x y u e) (fun u => avoid hab h₅ x y u e))
  have hh := reserve_end h₄ (skip_distinct he) (skip_distinct he') (h.diags (e:=Q i) hx.right)
    (unused_end hab hw h₆)
  change D.used a b j + (D.p i+D.first i) + (D.l k+D.last k) + D.l i ≤ _ at hh
  unfold size at *
  omega

end Data

end Duo

end RankCompetition.TR05.Jet
