module

public import RankCompetition.TR05.JetTerminalFlexView

/-!
At zero excess add at most N−1 auxiliary columns. The same number will be deducted before counting actual derivatives.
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
variable [Fintype I] (D : Net I) (i : I)

def spareCol (z : I → Seed A B) (q : Fin (D.n i-1)) :
    Board (↥(D.F i)) A (D.n i) × Grid A B :=
  ((fun _ => stamp (z i) (D.n i-1) ⟨q.val+1,by omega⟩),0)

def spare (z : I → Seed A B) : D.Room i A B :=
  Submodule.span ℝ (Set.range (D.spareCol i z))

def extra (a : ℕ) (z : I → Seed A B) : D.Room i A B :=
  if D.rem a i=0 then D.frame i z ⊔ D.spare i z else D.frame i z

theorem lower (a : ℕ) (z : I → Seed A B) : D.frame i z ≤ D.extra i a z := by
  unfold extra
  split
  · exact le_sup_left
  exact le_rfl

theorem Read.enlarge {D : Net I} {i : I} {z : I → Seed A B} {M P : D.Room i A B}
    (h : D.Read i z M) (hle : M≤P) : D.Read i z P :=
  ⟨h.core.enlarge hle,fun p hp t => hle (h.ownX p hp t),fun p hp t => hle (h.ownY p hp t),
    fun s hs p hp t => hle (h.spread s hs p hp t),fun s p hp => hle (h.radial s p hp)⟩

theorem extra_read (a : ℕ) (z : I → Seed A B) : D.Read i z (D.extra i a z) :=
  (D.basic i z).enlarge (D.lower i a z)

theorem extra_le [Fintype A] [Fintype B] (a : ℕ) (z : I → Seed A B) :
    finrank ℝ (D.extra i a z) ≤ finrank ℝ (D.frame i z) + D.slack a i := by
  by_cases he : D.rem a i=0
  · rw [extra,slack,ite_eq_left he,ite_eq_left he]
    have hm : finrank ℝ (D.spare i z) ≤ D.n i-1 := by
      have hl := (Fintype.linearCombination ℝ (D.spareCol i z)).finrank_range_le
      rw [Fintype.range_linearCombination,finrank_pi,Fintype.card_fin] at hl
      exact hl
    have hu := Submodule.finrank_sup_add_finrank_inf_eq (D.frame i z) (D.spare i z)
    omega
  rw [extra,slack,ite_eq_right he,ite_eq_right he,add_zero]

theorem padding (z : I → Seed A B) (hr : D.rem a i=0) (q : Fin (D.n i)) :
    (fun _ => stamp (z i) (D.n i-1) q) ∈ front (D.extra i a z) := by
  by_cases h : q.val = 0
  · have hw := (D.extra_read i a z).core.whole (D.n i-1) q (by omega)
    rw [mask_self] at hw
    exact ⟨_,hw,rfl⟩
  let p : Fin (D.n i-1) := ⟨q.val-1,by omega⟩
  have he : (⟨p.val+1,by unfold p;simp only;omega⟩ : Fin (D.n i)) = q := by
    apply Fin.ext
    unfold p
    simp only
    omega
  have hx : D.spareCol i z p ∈ D.extra i a z := by
    rw [extra,ite_eq_left hr]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,rfl⟩)
  refine ⟨_,hx,?_⟩
  change (fun _ => stamp (z i) (D.n i-1) ⟨p.val+1,by omega⟩) = _
  rw [he]

theorem plain_front (z : I → Seed A B) (hr : D.rem a i=0)
    (p : ℕ) (hp : p<D.n i) (q : Fin (D.n i)) :
    (fun _ => stamp (z i) p q) ∈ front (D.extra i a z) := by
  have h := (D.extra_read i a z).core
  by_cases hv : p+q.val<D.n i
  · have hw := h.whole p q hv
    rw [mask_self] at hw
    exact ⟨_,hw,rfl⟩
  let t : Fin (D.n i) := ⟨p+q.val-(D.n i-1),by omega⟩
  have hw := h.cut p q t hp (by unfold t;simp only;omega)
  rw [mask_self] at hw
  exact ((front (D.extra i a z)).sub_mem_iff_left (D.padding i z hr t)).mp ⟨_,hw,rfl⟩

end Net

end Terminal

end RankCompetition.TR05.Jet
