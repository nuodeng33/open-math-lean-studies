module

public import TensorFrontiers.TR10.Cubic.Verify.Index

/-! The vertex stars are certified by strict ordering and double counting. -/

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

def occurrence (T : Fin 4 → Fin n) (i : Fin n) : Bool :=
  T 0 == i || T 1 == i || T 2 == i || T 3 == i

theorem occurrence_iff (T : Fin 4 → Fin n) (i : Fin n) :
    occurrence T i ↔ ∃ j, T j = i := by
  simp [occurrence, Fin.exists_fin_succ, or_assoc]

def scan (F : Fin m → Fin 4 → Fin n) (i : Fin n) (lo : ℕ) :
    List (Fin m) → Bool
  | [] => true
  | t :: ts => Nat.ble lo t.val && occurrence (F t) i && scan F i (t.val+1) ts

theorem scan_sound {i : Fin n} {lo : ℕ} {ts : List (Fin m)} (h : scan F i lo ts) :
    ts.Nodup ∧ ∀ t ∈ ts, lo ≤ t.val ∧ ∃ a, F t a = i := by
  induction ts generalizing lo with
  | nil => simp
  | cons t ts ih =>
    simp only [scan, Bool.and_eq_true, Nat.ble_eq, occurrence_iff] at h
    obtain ⟨hn,hm⟩ := ih h.2
    constructor
    · exact List.nodup_cons.mpr ⟨fun ht => by have := (hm _ ht).1; omega, hn⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact h.1
    obtain ⟨h₁,h₂⟩ := hm u hu
    exact ⟨by omega,h₂⟩

variable {inc : Fin n → List (Fin m)}

def incidence (F : Fin m → Fin 4 → Fin n) (inc : Fin n → List (Fin m)) (i : Fin n) :=
  scan F i 0 (inc i)

def sizeOfRow (inc : Fin n → List (Fin m)) (i : Fin n) : ℤ :=
  Int.ofNat (inc i).length

def layer (p : Fin m → Fin n → ℂ) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun t => p t i ≠ 0

theorem layer_sum (hc : Upper.Circuits θ F p c) :
    (∑ i, (layer p i).card) = 4 * m := by
  simp only [layer, Finset.card_filter]
  rw [sum_comm]
  have h (t : Fin m) : (∑ i, if p t i ≠ 0 then 1 else 0) = (4 : ℕ) := by
    simpa only [supp, Finset.card_filter] using four hc t
  simp_rw [h]
  simp [mul_comm]

theorem inc_sound (hc : Upper.Circuits θ F p c) (h : ∀ i, incidence F inc i)
    (ht : (∑ i, sizeOfRow inc i) = 4 * (m : ℤ)) :
    (∀ i t, t ∈ inc i ↔ p t i ≠ 0) ∧ ∀ i, (inc i).Nodup := by
  have hn (i : Fin n) := (scan_sound (h i)).1
  have hs (i : Fin n) : (inc i).toFinset ⊆ layer p i := by
    intro t hmem
    have h' := (scan_sound (h i)).2 t (List.mem_toFinset.mp hmem)
    exact mem_filter.mpr ⟨mem_univ _, (present hc _ _).mpr h'.2⟩
  have hcard : (∑ i, (inc i).toFinset.card) = 4 * m := by
    simp_rw [fun i => List.toFinset_card_of_nodup (hn i)]
    change (∑ i, ((inc i).length : ℤ)) = _ at ht
    exact_mod_cast ht
  refine ⟨fun i t => ?_,hn⟩
  have hEq : (inc i).toFinset = layer p i := by
    apply Finset.eq_of_subset_of_card_le (hs i)
    by_contra! hlt
    have he := Finset.sum_lt_sum (s := univ) (fun j _ => Finset.card_le_card (hs j))
      ⟨i,mem_univ _,hlt⟩
    rw [layer_sum hc,hcard] at he
    exact lt_irrefl _ he
  rw [← List.mem_toFinset,hEq]
  simp [layer]

end TensorFrontiers.TR10.Cubic.Verify
