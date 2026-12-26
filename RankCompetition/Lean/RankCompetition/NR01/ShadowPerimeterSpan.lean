module

public import RankCompetition.NR01.ShadowPerimeterEnd

/-!
# Restricting the hypotheses to the encountered interval
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {e f : Fin n}

def Band (a : Fin n) : Prop :=
  ∀ j, (j-a).val ≤ d+2 → F.regular j ∧ F.dual.regular j

theorem limit (h : F.Clean U e) (hs : Stretch (F.block U) a b)
    (ha : F.Band a) (hf : F.B f ⊆ U) : (f-a).val ≤ (b-a).val := by
  have hle := (short_run hs).trans (F.card_block h.size)
  have hr : (b+1-a).val ≤ d+2 := by
    rw [show b+1-a = b-a+1 by abel,Fin.val_add,Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < n by have := F.size;omega)]
    exact (Nat.mod_le _ _).trans (by omega)
  obtain ⟨ha₁,ha₂⟩ := ha a (by simp)
  exact interval_rows F.size ((by decide : 0 < 2).trans_le hs.len)
    (F.clean_step h (hs.ends F.size).1 hs.before ha₂ ha₁ (Or.inr rfl) (Or.inl rfl) hf)
    (F.clean_step h (hs.ends F.size).2.2.1 hs.after (ha b (by omega)).2
      (ha _ hr).1 (Or.inl rfl) (Or.inr rfl) hf)

theorem close_pair (h : F.Clean U e) (hs : Stretch (F.block U) a b) (hba : F.Band a) (ha : F.dual.ready a) :
    ∃ t, F.Fixed U t ∧ F.B a ⊆ U.erase t ∧ F.B b ⊆ U.erase t := by
  have hx := (hs.ends F.size).1
  obtain ⟨t,g,_,he⟩ := F.terminal h.size hx hs.before (a := a) ha.1 (hba a (by simp)).1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨s,hsm,hsn,_⟩ := F.missing h.size hx
  have hsn' : s ∉ F.B a := fun e => hsn (F.B_right a e)
  have hst : s ≠ t := fun e => hsn (e.symm ▸ g.fixed _ hx)
  obtain ⟨f,hf,hsub⟩ := F.counterpart ha hsn'
  have hsub' := hsub.trans (insert_subset (mem_erase.mpr ⟨hst,hsm⟩) he)
  have hle := F.limit h hs hba (hsub'.trans (erase_subset _ _))
  have hp := Joint.past_start hf
  have hm := hs.run _ hp hle
  have eq : f = b := by
    suffices hs : f-a = b-a from sub_left_inj.mp hs
    apply Fin.ext
    by_contra hn
    have hne : (f+1-a).val = (f-a).val + 1 := by
      rw [show f+1-a = f-a+1 by abel,Fin.val_add,Fin.val_one',
        Nat.mod_eq_of_lt (show 1 < n by have := F.size;omega),Nat.mod_eq_of_lt (by omega)]
    have hm' := hs.run (f+1) (by omega) (by omega)
    exact notMem_erase _ _ (hsub' (F.next_support hm hm' g (hba _ (hle.trans ((short_run hs).trans ((F.card_block h.size).trans (by omega))))).2))
  exact ⟨t,g,he,eq ▸ hsub'⟩

theorem push_det (g : F.Fixed U t) (h : F.Push U t i j)
    (ha : F.B a ⊆ U.erase t) (hb : F.B b ⊆ U.erase t) :
    chordDet (root a) (spin n * root a) (root b) (spin n * root b) (root i) (root j) = 0 ∧
      (¬incidentAt a i → ¬incidentAt a j) ∧ (¬incidentAt b i → ¬incidentAt b j) := by
  have hne : i ≠ j := fun e => F.push_away g h (e ▸ h.src)
  obtain ⟨c,hc,he⟩ := F.push_scales g h
  have h1 := F.transfer_zero g h he ha
  have h2 := F.transfer_zero g h he hb
  refine ⟨slack_lines hne (by rw [h1,h2];ring),?_,?_⟩
  · intro hn hx
    rw [(zero_at F.size).mpr hx] at h1
    exact hn ((zero_at F.size).mp ((mul_eq_zero.mp h1.symm).resolve_left hc.ne'))
  intro hn hx
  rw [(zero_at F.size).mpr hx] at h2
  exact hn ((zero_at F.size).mp ((mul_eq_zero.mp h2.symm).resolve_left hc.ne'))

end Perimeter

end RankCompetition.NR01.Odd.Cubic
