module

public import RankCompetition.TR05.JetClusterMidOddRows

/-!
Distribute low-row packets over a final interval. Rows already in
the interval move one place around it to avoid their own positions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

def redirect (h l i : ℕ) :=
  if i < h then h+i%(l-h) else if i+1<l then i+1 else h

def slot (h l i : ℕ) := if i<h then i/(l-h) else (l-1)/(l-h)

variable {h l i j : ℕ}

theorem redirect_ok (hl : h+2 ≤ l) (hi : i < l) :
    h ≤ redirect h l i ∧ redirect h l i < l ∧ redirect h l i ≠ i := by
  have := Nat.mod_lt i (show 0 < l-h by omega)
  unfold redirect
  split_ifs <;> omega

theorem slot_before (hl : h+2 ≤ l) (hi : i < h) : i/(l-h) < (l-1)/(l-h) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < l-h)).mpr
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self i (l-h)
  omega

theorem route_unique (hl : h+2 ≤ l) (hi : i < l) (hj : j < l)
    (h₀ : redirect h l i = redirect h l j) (h₁ : slot h l i = slot h l j) : i = j := by
  by_cases ha : i < h
  · have hb : j < h := by
      by_contra hn
      have := slot_before hl ha
      simp only [slot,ha,hn,ite_true,ite_false] at h₁
      omega
    simp only [redirect,ha,hb,ite_true,Nat.add_right_inj] at h₀
    simp only [slot,ha,hb,ite_true] at h₁
    have he := Nat.div_add_mod i (l-h)
    rw [h₀,h₁] at he
    exact he.symm.trans (Nat.div_add_mod j (l-h))
  have hb : ¬ j < h := by
    intro hn
    have := slot_before hl hn
    simp only [slot,ha,hn,ite_true,ite_false] at h₁
    omega
  simp only [redirect,ha,hb,ite_false] at h₀
  split_ifs at h₀ <;> omega

def recipients (A h l j : ℕ) :=
  univ.filter (fun i : Fin A => i.val < l ∧ redirect h l i.val = j)

theorem redirect_count (A j : ℕ) (hl : h+2 ≤ l) :
    (recipients A h l j).card ≤ (l-1)/(l-h)+1 := by
  let f (i : ↥(recipients A h l j)) : Fin ((l-1)/(l-h)+1) :=
    ⟨slot h l i.val.val,by
      unfold slot
      split
      · rename_i hi
        have := slot_before hl hi
        omega
      · omega⟩
  have hi : Function.Injective f := by
    intro i k he
    obtain ⟨_,hi,hu⟩ := mem_filter.mp i.property
    obtain ⟨_,hk,hv⟩ := mem_filter.mp k.property
    apply Subtype.ext
    apply Fin.ext
    exact route_unique hl hi hk (hu.trans hv.symm) (congrArg Fin.val he)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem Bounds.overflow (H : Bounds A q s) (j : ℕ) :
    (recipients A (2*s-A) (A-s) j).card * (2*((s-q)/2)) ≤ q := by
  by_cases hz : (s-q)/2=0
  · simp [hz]
  let l := A-s
  let h := 2*s-A
  have := H.pos
  have := H.hab
  have := H.short
  have := H.count
  have hl : h+2 ≤ l := by unfold h l; omega
  let m := (l-1)/(l-h)+1
  have hs : m*(l-h) ≤ l-1+(l-h) := by
    unfold m
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  apply le_trans (Nat.mul_le_mul_right _ (redirect_count A j hl))
  have hx : 2*((s-q)/2)+(q-2*h) ≤ l-h := by unfold h l; omega
  have hy := Nat.mul_le_mul_left m hx
  rw [mul_add] at hy
  have hw := Nat.mul_le_mul_right (q-2*h) (show 1 ≤ m from Nat.succ_pos _)
  change m*(2*((s-q)/2)) ≤ q
  unfold h l at *
  omega

end RankCompetition.TR05.Jet.Cluster.MidOdd
