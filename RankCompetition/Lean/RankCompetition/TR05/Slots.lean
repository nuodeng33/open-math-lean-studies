module

public import RankCompetition.TR05.Certificate
public import RankCompetition.TR05.GroupBlock

/-!
A list of free coordinates certifies a row of a Segre tensor precisely
when no factor occurs twice. The labels within one mode can be arbitrary.
-/

@[expose] public section
set_option autoImplicit false
open Finset RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Radix

variable {d h : ℕ} {n : Fin d → ℕ} {p : Full n} {π : Fin h → Fin d}

def balanced (n : Fin d → ℕ) (π : Fin h → Fin d) : Bool :=
  (List.finRange d).all fun i =>
    ((List.finRange h).filter fun j => decide (π j = i)).length == n i - 1

theorem slots (p : Full n) (hb : balanced n π = true) :
    ∃ e : Fin h ≃ Coord p univ, ∀ j, (e j).1.val = π j := by
  classical
  let f (j : Fin h) : ↥(univ : Finset (Fin d)) := ⟨π j,mem_univ _⟩
  have he (i : ↥(univ : Finset (Fin d))) :
      Fintype.card {j // f j = i} = Fintype.card {j : Fin (n i) // j ≠ p i} := by
    simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
    have hl := List.all_eq_true.mp hb i.val (List.mem_finRange _)
    rw [beq_iff_eq] at hl
    rw [Fintype.card_subtype,← List.toFinset_finRange h,
      List.filter_toFinset,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    simpa only [f,Subtype.ext_iff] using hl
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivOfCardEq (he i)),fun _ => rfl⟩

theorem cell {S : Finset (Fin d)} (s : Finset (Coord p S))
    (hi : Set.InjOn (fun j : Coord p S => j.1) ↑s) :
    ∃ q : Cell n S, (chart p S).mask q = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,(chart p S).empty⟩
  | @insert u s hu ih =>
    obtain ⟨q,hq⟩ := ih (hi.mono (fun _ hx => Finset.mem_insert_of_mem hx))
    obtain ⟨i,k⟩ := u
    refine ⟨Function.update q i k.val,?_⟩
    change mask p S q = s at hq
    change mask p S _ = _
    ext ⟨j,l⟩
    rw [mem_mask,mem_insert]
    by_cases e : j = i
    · subst j
      have hn : (⟨i,l⟩ : Coord p S) ∉ s := by
        intro hm
        exact hu ((hi (mem_insert_of_mem hm) (mem_insert_self ..) rfl) ▸ hm)
      simp [hn,Subtype.ext_iff,eq_comm]
    rw [Function.update_of_ne e, ← hq, mem_mask]
    simp [e]

theorem cell_map {e : Fin h ≃ Coord p univ}
    (he : ∀ j, (e j).1.val = π j) {s : List (Fin h)} (hs : (s.map π).Nodup) :
    ∃ q, (chart p univ).mask q = s.toFinset.map e.toEmbedding := by
  apply cell
  intro u hu v hv h
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
  exact congrArg e (List.inj_on_of_nodup_map hs (List.mem_toFinset.mp hi)
    (List.mem_toFinset.mp hj) (by rw [← he,← he];exact congrArg Subtype.val h))

end RankCompetition.TR05.Radix
