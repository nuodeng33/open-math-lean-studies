module

public import RankCompetition.TR05.JetClusterMidOddSpace

/-!
Turn sufficient packet inequalities into a cluster plan.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

theorem details (q s : ℕ) (P : Flights A) (e : Cell A)
    (hc : 0 < (packs q s P e).count) :
    0 < (packs q s P e).n ∧ (packs q s P e).n ≤ 4 ∧
    ((packs q s P e).n = 1 → sent P e.1 < size q s e.1) ∧
    (1 < (packs q s P e).n → 0 < (P e.1 e.2.1).mass) := by
  obtain ⟨i,j,t⟩ := e
  fin_cases t <;> norm_num [packs,Packet.mass] at hc <;>
    norm_num [packs,Packet.mass] <;> first | omega | (split at hc <;> omega)

namespace Fits

variable {P : Flights A} {H : Bounds A q s} (D : Fits H P)

include D in
theorem cross (i : Fin A) (h : sent P i < size q s i) :
    size q s i + size q s (H.rotate i) ≤ 2*q+1 := by
  have hn : ¬ (A-s ≤ i.val ∧ i.val < s) := by
    intro he
    have := (D.high i he.1 he.2).1
    have := small q s i
    omega
  have := H.pos
  have := H.short
  simp only [size,H.step]
  split_ifs <;> omega

include D in
theorem routes (e : Cell A) (hc : 0 < (packs q s P e).count) :
    0 < (packs q s P e).n ∧ size q s (packs q s P e).src + 1 ≤
      2*q+1-size q s (H.rotate (packs q s P e).src)+(packs q s P e).n ∧
    (1 < (packs q s P e).n →
      (packs q s P e).dst ≠ (packs q s P e).src ∧
      (packs q s P e).dst ≠ H.rotate (packs q s P e).src ∧
      (packs q s P e).n + size q s (H.rotate.symm (packs q s P e).dst) +
        size q s (packs q s P e).dst ≤ 2*q+A) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := details q s P e hc
  rw [show (packs q s P e).src=e.1 from src q s P e.1 e.2.1 e.2.2,
    show (packs q s P e).dst=e.2.1 from dst q s P e.1 e.2.1 e.2.2]
  refine ⟨h₀,?_,?_⟩
  · by_cases h : (packs q s P e).n = 1
    · have := D.cross _ (h₂ h)
      omega
    have := small q s e.1
    have := small q s (H.rotate e.1)
    omega
  intro h
  obtain ⟨hi,hj⟩ := D.apart _ _ (h₃ h)
  have := H.ha
  have := small q s e.2.1
  have := small q s (H.rotate.symm e.2.1)
  exact ⟨hi,hj,by omega⟩

include D in
theorem build :
    ∃ (T : Type) (_ : Fintype T) (R : Plan (Fin A) T),
      R.Ready (2*q+1) (2*q+A) (A*q+s) := by
  refine Batches.build (packs q s P) H.rotate H.turn (size q s) (squares q s P)
    (received P) (bill P) D.length D.fewer ?_ D.rows D.routes
  exact fun i => ⟨(D.outgoing i).1,(D.outgoing i).2,incoming q s P i⟩

end Fits

end RankCompetition.TR05.Jet.Cluster.MidOdd
