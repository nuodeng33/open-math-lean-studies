module

public import TensorFrontiers.TR10.HighDegree.Readout

/-! Transferring a row recurrence inside a component to every diagonal moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

def blend (I : Finset (Fin d)) (x b : Space n) : Config d n :=
  fun i => if i ∈ I then x else b

theorem match_slots (I J : Finset (Fin d)) (h : I.card = J.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, i ∈ I ↔ π i ∈ J := by
  let e : {i // i ∈ I} ≃ {j // j ∈ J} := Finset.equivOfCardEq h
  let f : {i // i ∉ I} ≃ {j // j ∉ J} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      exact congrArg (Fintype.card (Fin d) - ·) (Fintype.card_congr e))
  refine ⟨Equiv.subtypeCongr e f, fun i => ?_⟩
  by_cases hi : i ∈ I
  · have he : Equiv.subtypeCongr e f i = (e ⟨i, hi⟩).val := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hi]
    exact iff_of_true hi (by rw [he]; exact (e ⟨i, hi⟩).property)
  have he : Equiv.subtypeCongr e f i = (f ⟨i, hi⟩).val := by
    simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hi]
  exact iff_of_false hi (by rw [he]; exact (f ⟨i, hi⟩).property)

theorem ev_blend {T : Tensor d n} (hs : Symmetric T) (I J : Finset (Fin d))
    (h : I.card = J.card) (x b : Space n) :
    ev T (blend I x b) = ev T (blend J x b) := by
  obtain ⟨π, hp⟩ := match_slots I J h
  have he : blend I x b = (blend J x b) ∘ π := by
    funext i
    simp only [Function.comp_apply, blend, hp]
  rw [he, ev_symmetric hs]

def before (l : Space r) (A : Sq r) (q : ℕ) : Plane r :=
  Submodule.span ℂ (Set.range fun j : Fin q => l ᵥ* A^j.val)

variable {T : Tensor d n} {F : Frame T r} {i h : Fin d} {C : Finset (Fin d)}

namespace System

variable (S : System F)

theorem one_more (ha : S.Aligned i h) (x : Space n) (q : ℕ) :
    F.l ᵥ* (S.R h x)^q ᵥ* S.R i x = F.l ᵥ* (S.R h x)^(q+1) := by
  rw [vecMul_vecMul, ((S.R_comm h i x x).pow_left q).eq, ← vecMul_vecMul,
    ha.2.2 x, vecMul_vecMul, ← pow_succ']

theorem aligned_block (hc : ∀ i ∈ C, S.Aligned i h) (x : Space n)
    (J : Finset (Fin d)) (hj : Disjoint C J) (q : ℕ) :
    (F.l ᵥ* (S.R h x)^q) ⬝ᵥ F.m (blend (C ∪ J) x S.c) =
    (F.l ᵥ* (S.R h x)^(q+C.card)) ⬝ᵥ F.m (blend J x S.c) := by
  induction C using Finset.induction_on generalizing q with
  | empty => simp
  | @insert i C hi ih =>
    have ha := hc i (mem_insert_self _ _)
    have hd : i ∉ J := fun e => Finset.disjoint_left.mp hj (mem_insert_self _ _) e
    have he : Function.update (blend (insert i C ∪ J) x S.c) i S.c =
        blend (C ∪ J) x S.c := by
      funext t
      by_cases ht : t = i
      · simp [ht, blend, hi, hd]
      simp [ht, blend]
    have hx : blend (insert i C ∪ J) x S.c i = x := by simp [blend]
    rw [S.R_word ha.1 (blend (insert i C ∪ J) x S.c), he, hx,
      dotProduct_mulVec, S.one_more ha,
      ih (fun t ht => hc t (mem_insert_of_mem ht))
        (Disjoint.mono_left (subset_insert _ _) hj), card_insert_of_notMem hi]
    rw [show q + 1 + C.card = q + (C.card + 1) by omega]

theorem blend_row (hc : ∀ i ∈ C, S.Aligned i h) (x : Space n)
    (J : Finset (Fin d)) (hj : Disjoint C J) :
    ev T (blend (C ∪ J) x S.c) =
    (F.l ᵥ* (S.R h x)^C.card) ⬝ᵥ F.m (blend J x S.c) := by
  rw [← F.eval]
  simpa only [pow_zero, vecMul_one, zero_add] using S.aligned_block hc x J hj 0

theorem all_moments (hs : Symmetric T) (hc : ∀ i ∈ C, S.Aligned i h) (x : Space n)
    (hr : F.l ᵥ* (S.R h x)^C.card ∈ before F.l (S.R h x) C.card)
    (I : Finset (Fin d)) :
    ev T (blend I x S.c) =
      (F.l ᵥ* (S.R h x)^I.card) ⬝ᵥ F.m (blend ∅ x S.c) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases he : I.card ≤ C.card
    · obtain ⟨K, hk, hcard⟩ := Finset.exists_subset_card_eq he
      rw [ev_blend hs I (K ∪ ∅) (by simp [hcard])]
      simpa only [hcard] using S.blend_row (fun i hi => hc i (hk hi)) x ∅ (by simp)
    let Jsize := I.card - C.card
    have hjc : Jsize ≤ (Cᶜ).card := by
      have hh := Finset.card_le_univ I
      rw [card_compl]
      exact Nat.sub_le_sub_right hh _
    obtain ⟨J, hj, hJ⟩ := Finset.exists_subset_card_eq hjc
    have hd : Disjoint C J := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_compl.mp (hj h₂)) h₁
    have hi : I.card = C.card + J.card := by unfold Jsize at hJ; omega
    let v := F.m (blend J x S.c)
    let w := (S.R h x)^J.card *ᵥ F.m (blend ∅ x S.c)
    have hp : before F.l (S.R h x) C.card ≤ LinearMap.ker (dot (v - w)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      obtain ⟨K, hK, hk⟩ := Finset.exists_subset_card_eq k.isLt.le
      have hkJ := Disjoint.mono_left hK hd
      have hkcard := Finset.card_union_of_disjoint hkJ
      have hlt : (K ∪ J).card < I.card := by omega
      obtain ⟨L, hL, hl⟩ := Finset.exists_subset_card_eq hlt.le
      have hss : L ⊂ I := ⟨hL, fun hh => (Nat.not_le.mpr hlt) ((Finset.card_le_card hh).trans hl.le)⟩
      have hl' := ih L hss
      rw [ev_blend hs L (K ∪ J) hl, S.blend_row (fun i hi => hc i (hK hi)) x J hkJ,
        hl, hkcard, hk, pow_add, ← vecMul_vecMul, ← dotProduct_mulVec _ ((S.R h x)^J.card)] at hl'
      change (v - w) ⬝ᵥ (F.l ᵥ* (S.R h x)^k.val) = 0
      rw [dotProduct_comm, dotProduct_sub, sub_eq_zero]
      exact hl'
    have heq := hp hr
    change (v - w) ⬝ᵥ (F.l ᵥ* (S.R h x)^C.card) = 0 at heq
    rw [dotProduct_comm, dotProduct_sub, sub_eq_zero] at heq
    rw [ev_blend hs I (C ∪ J) (by rw [card_union_of_disjoint hd, hi]),
      S.blend_row hc x J hd, hi, pow_add, ← vecMul_vecMul, ← dotProduct_mulVec _ ((S.R h x)^J.card)]
    exact heq

theorem transfer {C : Finset (Fin d)} (hs : Symmetric T) (ha : Available F h)
    (hc : ∀ i ∈ C, S.Aligned i h)
    (hr : ∀ x, F.l ᵥ* (S.R h x)^C.card ∈ before F.l (S.R h x) C.card) :
    SymBorder T r := by
  apply S.transfer_diagonal hs ha (F.m (blend ∅ S.c S.c))
  intro x
  have he := S.all_moments hs hc x (hr x) univ
  rw [dotProduct_mulVec]
  rw [show blend (univ : Finset (Fin d)) x S.c = (fun _ => x) by funext i; simp [blend],
    show blend (∅ : Finset (Fin d)) x S.c = blend ∅ S.c S.c by funext i; simp [blend]] at he
  simpa using he

end System

end TensorFrontiers.TR10.HighDegree
