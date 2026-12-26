module

public import RankCompetition.NR01.ShadowExpansion

/-!
# Intervals of consecutive points in a proper subset of the cycle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Fin.CommRing

variable [NeZero n] {S : Finset (Fin n)} {a b i : Fin n}

structure Stretch (S : Finset (Fin n)) (a b : Fin n) : Prop where
  before : a ∉ S
  after : b+1 ∉ S
  run : ∀ i, 0 < (i-a).val → (i-a).val ≤ (b-a).val → i ∈ S
  len : 2 ≤ (b-a).val

theorem short_run (h : Stretch S a b) : (b-a).val ≤ S.card := by
  let f := fun i : ℕ => a + ((i+1 : ℕ) : Fin n)
  have hdist (i : ℕ) (hi : i < (b-a).val) : (f i - a).val = i+1 := by
    have := (b-a).isLt
    rw [show f i - a = ((i+1 : ℕ) : Fin n) by unfold f; abel,
      Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hinj : Set.InjOn f (↑(range (b-a).val) : Set ℕ) := by
    intro i hi j hj he
    have e := (hdist _ (mem_range.mp hi)).symm.trans
      ((congrArg (fun x => (x-a).val) he).trans (hdist _ (mem_range.mp hj)))
    exact Nat.succ.inj e
  have hsub : (range (b-a).val).image f ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ht := mem_range.mp hi
    apply h.run
    · rw [hdist _ ht];omega
    rw [hdist _ ht];omega
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj,card_range] at hle
  exact hle

theorem start_run (hs : S.card < n) (hi : i ∈ S) (hi' : i+1 ∈ S) :
    ∃ a, a ∉ S ∧ a+1 ∈ S ∧ a+1+1 ∈ S := by
  have hmiss : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin];omega)
  obtain ⟨a,ha,hmin⟩ := Sᶜ.exists_min_image (fun x => (i-x).val) hmiss
  have han := mem_compl.mp ha
  have hne : i ≠ a := fun e => han (e ▸ hi)
  have hd : 0 < (i-a).val := by
    by_contra! h
    have h0 : i-a = 0 := Fin.ext (by rw [Fin.val_zero];omega)
    exact hne (sub_eq_zero.mp h0)
  have h1 : 1 < n := by have := (i-a).isLt;omega
  have hsub (t : Fin n) (ht : 0 < (i-t).val) :
      (i-(t+1)).val+1 = (i-t).val := by
    rw [show i-(t+1) = i-t-1 by abel,Fin.val_sub,Fin.val_one',
      Nat.mod_eq_of_lt h1,show n-1+(i-t).val = n+((i-t).val-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hfirst : a+1 ∈ S := by
    by_contra hn
    have := hmin _ (mem_compl.mpr hn)
    have := hsub _ hd
    omega
  refine ⟨a,han,hfirst,?_⟩
  by_cases e : i = a+1
  · rw [e] at hi';exact hi'
  have hd' : 0 < (i-(a+1)).val := by
    by_contra! h
    have h0 : i-(a+1) = 0 := Fin.ext (by rw [Fin.val_zero];omega)
    exact e (sub_eq_zero.mp h0)
  by_contra hn
  have := hmin _ (mem_compl.mpr hn)
  have := hsub _ hd
  have := hsub _ hd'
  omega

theorem dist_step (hn : 3 ≤ n) (a : Fin n) :
    (a+1-a).val = 1 ∧ (a+1+1-a).val = 2 := by
  rw [show a+1-a = 1 by abel,show a+1+1-a = 1+1 by abel,
    Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,rfl⟩

theorem back_dist (hn : 3 ≤ n) (hi : 0 < (i-a).val) :
    (i-(a+1)).val + 1 = (i-a).val := by
  rw [show i-(a+1) = i-a-1 by abel,Fin.val_sub,Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < n by omega),show n-1+(i-a).val = n+((i-a).val-1) by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  omega

theorem stretch_exists (hn : 3 ≤ n) (hs : S.card < n) (hi : i ∈ S) (hi' : i+1 ∈ S) :
    ∃ a b, Stretch S a b := by
  obtain ⟨a,ha,h1,h2⟩ := start_run hs hi hi'
  obtain ⟨z,hz,hmin⟩ := Sᶜ.exists_min_image (fun x => (x-(a+1)).val)
    ⟨a,mem_compl.mpr ha⟩
  have hne := mem_compl.mp hz
  have hdist : z-1-a = z-(a+1) := by abel
  refine ⟨a,z-1,ha,by rw [sub_add_cancel];exact hne,?_,?_⟩
  · intro j hj hj'
    rw [hdist] at hj'
    by_contra h
    have := hmin j (mem_compl.mpr h)
    have := back_dist hn hj
    omega
  rw [hdist]
  by_contra! h
  have he : z-(a+1) = 0 ∨ z-(a+1) = 1 := by
    rw [Fin.ext_iff,Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Fin.val_zero]
    omega
  rcases he with he|he
  · exact hne ((sub_eq_zero.mp he).symm ▸ h1)
  rw [sub_eq_iff_eq_add,add_comm] at he
  exact hne (he.symm ▸ h2)

theorem Stretch.ends (h : Stretch S a b) (hn : 3 ≤ n) :
    a+1 ∈ S ∧ a+1+1 ∈ S ∧ b ∈ S ∧ b-1 ∈ S := by
  have hl := h.len
  obtain ⟨h1,h2⟩ := dist_step hn a
  have h3 := back_dist hn (show 0 < (b-a).val by omega)
  rw [show b-(a+1) = b-1-a by abel] at h3
  exact ⟨h.run _ (by omega) (by omega),h.run _ (by omega) (by omega),
    h.run _ (by omega) le_rfl,h.run _ (by omega) (by omega)⟩

end RankCompetition.NR01.Odd.Cubic
