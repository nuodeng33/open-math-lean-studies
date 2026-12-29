module

public import RankCompetition.TR05.RadixTest
public import Mathlib.Tactic.Ring

/-!
Encode the coefficients of derivatives along a common binomial path.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
namespace RankCompetition.TR05.Jet.Binomial

open Radix
variable {d a h k b t p B M : ℕ} {m : Fin a → ℕ} {π : Fin h → Fin a}
variable {w : Fin h → ℕ} {rows : List (List (Fin h))}
def index (i : Fin h) (j : Fin t) := t*i.val+j.val

def row (B t : ℕ) (w : Fin h → ℕ) (s : List (Fin h)) : Word :=
  let l := (s.map w).sum
  total (fun i : Fin h => total (fun j : Fin t =>
    scale ((l-w i).choose j.val) (atom B (index i j))) (List.finRange t)) s

def readout (z : Fin h → Fin t → ℝ) (v : ℕ) : ℝ :=
  if hl : v/t<h then if hj : v%t<t then z ⟨v/t,hl⟩ ⟨v%t,hj⟩ else 0 else 0

def equation (w : Fin h → ℕ) (s : Finset (Fin h)) (z : Fin h → Fin t → ℝ) :=
  ∑ i ∈ s, ∑ j : Fin t, (((∑ i ∈ s, w i)-w i).choose j.val : ℝ) * z i j

def Clear (w : Fin h → ℕ) (t : ℕ) (rows : List (List (Fin h))) : Prop :=
  ∀ z : Fin h → Fin t → ℝ, (∀ s ∈ rows, equation w s.toFinset z = 0) → z = 0

def Certified (m : Fin a → ℕ) (t : ℕ) : Prop :=
  ∃ (h : ℕ) (π : Fin h → Fin a) (w : Fin h → ℕ) (rows : List (List (Fin h))),
    balanced m π = true ∧ (∀ s ∈ rows, (s.map π).Nodup) ∧ Clear w t rows

theorem index_lt (i : Fin h) (j : Fin t) : index i j < t*h := by
  have hl := Nat.mul_le_mul_left t i.isLt
  rw [Nat.mul_succ] at hl
  unfold index
  omega

theorem read_at (z : Fin h → Fin t → ℝ) (i : Fin h) (j : Fin t) :
    readout z (index i j) = z i j := by
  have ht : 0<t := by have := j.isLt;omega
  unfold readout index
  rw [add_comm, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt j.isLt,zero_add]
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,i.isLt,j.isLt]

theorem row_correct (B : ℕ) (w : Fin h → ℕ) (z : Fin h → Fin t → ℝ)
    {s : List (Fin h)} (hs : s.Nodup) :
    Spells B (readout z) (row B t w s) (equation w s.toFinset z) := by
  unfold row equation
  rw [List.sum_toFinset _ hs]
  apply spells_total
  intro i _
  rw [← List.toFinset_finRange t,List.sum_toFinset _ (List.nodup_finRange _)]
  apply spells_total
  intro j _
  rw [← read_at z i j,List.sum_toFinset _ hs]
  exact (Spells.one _).mul _

def valid (m : Fin a → ℕ) (π : Fin h → Fin a) (rows : List (List (Fin h))) :=
  balanced m π && rows.all (fun s => decide (s.map π).Nodup)

def check (b p M t : ℕ) (w : Fin h → ℕ) (rows : List (List (Fin h))) (cert : List ℕ) :=
  Radix.Residue.checked b p M (t*h) (rows.map (row (2^b) t w)) cert

theorem certified {cert : List ℕ} (ht : 0<t)
    (ha : valid m π rows = true) (hb : check b p M t w rows cert = true) :
    Certified m t := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ha
  refine ⟨h,π,w,rows,ha.1,ha.2,?_⟩
  intro z hz
  have H := Radix.Residue.sound (z:=readout z) (by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    rw [← hz _ hs]
    exact row_correct _ _ _ (List.Nodup.of_map _ (ha.2 _ hs))) (by
      intro v hv
      have hu := (Nat.le_div_iff_mul_le ht).mpr (show h*t ≤ v by rw [mul_comm];exact hv)
      unfold readout
      rw [dite_eq_right (by omega : ¬v/t<h)]) hb
  exact funext fun i => funext fun j => (read_at z i j).symm.trans (H _ (index_lt i j))

end RankCompetition.TR05.Jet.Binomial
