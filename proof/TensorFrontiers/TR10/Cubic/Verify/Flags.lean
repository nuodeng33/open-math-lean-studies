module

public import TensorFrontiers.TR10.Cubic.Verify.Curve

/-! A signed face has an integer minor and a three-bit vertex mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify

open Normalize
open Upper.Check (θ)

variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n}
  {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

abbrev Flag (m : ℕ) := Fin m × Fin 4

/-- Omission order carrying the boundary sign. -/
def left : Fin 4 → Fin 4 := ![1,0,0,0]
def mid : Fin 4 → Fin 4 := ![2,3,1,2]
def right : Fin 4 → Fin 4 := ![3,2,3,1]

theorem slots (a b : Fin 4) :
    b ≠ a ↔ left a = b ∨ mid a = b ∨ right a = b := by
  revert a b
  decide

def cut (F : Fin m → Fin 4 → Fin n) (x : Flag m) : Finset (Fin n) :=
  {F x.1 (left x.2), F x.1 (mid x.2), F x.1 (right x.2)}

def cutKey (F : Fin m → Fin 4 → Fin n) (x : Flag m) : ℕ :=
  bit (F x.1 (left x.2)) ||| bit (F x.1 (mid x.2)) ||| bit (F x.1 (right x.2))

def minor (F : Fin m → Fin 4 → Fin n) (x : Flag m) : ℤ :=
  let a := Int.ofNat (F x.1 (left x.2)).val
  let b := Int.ofNat (F x.1 (mid x.2)).val
  let d := Int.ofNat (F x.1 (right x.2)).val
  (b-a)*(d-a)*(d-b)

theorem cutKey_mem (F : Fin m → Fin 4 → Fin n) (x : Flag m) (k : ℕ) :
    (cutKey F x).testBit k ↔ ∃ v ∈ cut F x, v.val = k := by
  simp [cutKey,cut,Nat.testBit_or,test,or_assoc]

theorem key_cut {x y : Flag m} : cutKey F x = cutKey F y ↔ cut F x = cut F y := by
  constructor
  · intro he
    ext i
    have H := (cutKey_mem F x i.val).symm.trans
      (by rw [he, cutKey_mem] : _ ↔ ∃ v ∈ cut F y, v.val = i.val)
    simpa only [Fin.val_inj, exists_eq_right] using H
  intro he
  apply Nat.eq_of_testBit_eq
  intro k
  exact Bool.eq_iff_iff.mpr (by rw [cutKey_mem,cutKey_mem,he])

theorem cut_supp (hc : Upper.Circuits θ F p c) (x : Flag m) :
    cut F x = (supp (p x.1)).erase (F x.1 x.2) := by
  ext i
  rw [mem_erase, in_supp, present hc]
  simp only [cut,mem_insert,mem_singleton]
  by_cases h : ∃ j, F x.1 j = i
  · obtain ⟨j,rfl⟩ := h
    rw [and_iff_left (show ∃ k, F x.1 k = F x.1 j from ⟨j,rfl⟩)]
    simp only [ne_eq, (hc.distinct x.1).eq_iff]
    simpa only [ne_eq,eq_comm] using (slots x.2 j).symm
  refine iff_of_false (fun h' => h ?_) (fun he => h he.2)
  rcases h' with he|he|he <;> exact ⟨_,he.symm⟩

theorem cut_size (hc : Upper.Circuits θ F p c) (x : Flag m) : (cut F x).card = 3 := by
  rw [cut_supp hc,card_erase_of_mem (in_supp.mpr (hc.incidence _ _)),four hc]

theorem minor_cast (hc : Upper.Circuits θ F p c) (x : Flag m) :
    (minor F x : ℂ) = p x.1 (F x.1 x.2) := by
  rcases x with ⟨u,j⟩
  rw [hc.signed]
  fin_cases j <;> simp [minor, Upper.minors,left,mid,right,θ,Upper.curve_det] <;> ring

/-- Every contained triangle occurs as one of the four deletion flags. -/
theorem flag_of_three (hc : Upper.Circuits θ F p c) {K : Finset (Fin n)}
    (hk : K.card = 3) {t : Fin m} (hs : K ⊆ supp (p t)) :
    ∃ a : Fin 4, cut F (t,a) = K := by
  have hcard : (supp (p t) \ K).card = 1 := by
    rw [card_sdiff_of_subset hs, four hc,hk]
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hcard
  have hx : v ∈ supp (p t) \ K := by rw [hv];simp
  obtain ⟨i,hi⟩ := (present hc t v).mp (in_supp.mp (mem_sdiff.mp hx).1)
  refine ⟨i, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [cut_size hc,hk])
  rw [cut_supp hc]
  exact fun j hj => mem_erase.mpr ⟨fun e =>
    (mem_sdiff.mp hx).2 ((e.trans hi) ▸ hj), hs hj⟩

end TensorFrontiers.TR10.Cubic.Verify
