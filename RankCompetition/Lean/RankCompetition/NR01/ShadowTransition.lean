module

public import RankCompetition.NR01.ShadowParallelPair

/-!
# A block shorter than a semicircle admits nonparallel terminal rows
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

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)}

open Fin.CommRing

private theorem leave (S : Finset (Fin n)) (hs : S.card < n) (x : Fin n) (hx : x ∈ S) :
    ∃ m : ℕ, m < S.card ∧ x + (m : Fin n) ∈ S ∧ x + (m : Fin n) + 1 ∉ S := by
  by_contra! h
  have hmem (m : ℕ) (hm : m ≤ S.card) : x + (m : Fin n) ∈ S := by
    induction m with
    | zero => simp [hx]
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact h m hm (ih (by omega))
  let f : ℕ → Fin n := fun i => x + (i : Fin n)
  have hf : Set.InjOn f (↑(range (S.card+1)) : Set ℕ) := by
    intro i hi j hj he
    have h' : (i : Fin n) = j := add_left_cancel he
    have := mem_range.mp hi
    have := mem_range.mp hj
    have hval := congrArg Fin.val h'
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  have hsub : (range (S.card+1)).image f ⊆ S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hmem i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hle := card_le_card hsub
  rw [card_image_of_injOn hf,card_range] at hle
  omega

private theorem present (S : Finset (Fin n)) (hs : S.card < n) (hx : S.Nonempty) :
    ∃ a, a ∉ S ∧ a+1 ∈ S := by
  obtain ⟨i,hi⟩ := hx
  have hm : Sᶜ.Nonempty := card_pos.mp (by
    rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨a,ha⟩ := hm
  obtain ⟨m,_,hp,hq⟩ := leave Sᶜ
    (by rw [card_compl,Fintype.card_fin]; have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩); omega)
    a ha
  exact ⟨a+(m : Fin n),mem_compl.mp hp,not_not.mp (mt mem_compl.mpr hq)⟩

private theorem non_opposite (a : Fin n) (m : ℕ) (hm : m+m < n) :
    root a + root (a+(m : Fin n)) ≠ 0 := by
  intro h
  have e : root (a + (m : Fin n)) = -root a := by linear_combination h
  rw [add_root] at e
  have hroot : root (m : Fin n) = -1 :=
    mul_left_cancel₀ (nz a) (by rw [e,mul_neg_one])
  have hζ := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have h' : (spin n) ^ m = -1 := by
    rw [root_power,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at hroot
    exact hroot
  have he := hζ.dvd_of_pow_eq_one (m+m) (by change (spin n) ^ (m+m) = 1; rw [pow_add,h']; norm_num)
  have hz : m ≠ 0 := fun h => by subst m; norm_num at h'
  exact (Nat.le_of_dvd (by omega) he).not_gt hm

theorem nonparallel (hsize : 2*(d+1) < n) (hu : U.card = d+1) (hx : (F.block U).Nonempty) :
    ∃ a b t, F.boundary U a ∧ F.Gate U t a b ∧ root a + root b ≠ 0 := by
  have hle := F.card_block hu
  obtain ⟨a,ha,hb⟩ := present (F.block U) (by omega) hx
  obtain ⟨m,hm,he,hf⟩ := leave (F.block U) (by omega) (a+1) hb
  let e := a + ((m+1 : ℕ) : Fin n)
  have he' : F.boundary U e := by
    have heq : e = a+1+(m : Fin n) := by unfold e; rw [Nat.cast_succ]; abel
    exact Or.inl (by rw [heq]; exact ⟨he,hf⟩)
  have ha' : F.boundary U a := Or.inr ⟨hb,ha⟩
  obtain ⟨s,b,g⟩ := F.gate hu ha'
  obtain ⟨t,f,g'⟩ := F.gate hu he'
  by_cases ho : root a + root b = 0
  · refine ⟨e,f,t,he',g',?_⟩
    intro hp
    rcases F.parallel_same g ho g' hp he' with e'|e'
    · have heq : e = a+1+(m : Fin n) := by unfold e;rw [Nat.cast_succ];abel
      exact ha ((heq.symm.trans e') ▸ he)
    rw [← e'] at ho
    exact non_opposite a (m+1) (by omega) ho
  exact ⟨a,b,s,ha',g,ho⟩

end Joint

end RankCompetition.NR01.Odd.Cubic
