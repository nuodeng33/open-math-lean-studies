import OddBudget
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option

/-! The same real response table is tested in all orders of the 21
slots. Exchanging the spare with a selected slot is a reindexing of
this finite family and requires no symmetry of the response table. -/
noncomputable section
open Finset
open scoped Classical
namespace SignEnergy

abbrev Slot := Option Cell
abbrev Order21 := Equiv.Perm Slot
abbrev Paint := Slot → Option Hue

def pattern (A : Mask) (z : Option Hue) : Paint
  | none => z
  | some p => if p ∈ A then some p.1 else none

def coefs (f : Paint → ℝ) (σ : Order21) (A : Mask) : ℝ :=
  f (pattern A none ∘ σ.symm)

def linearCoefs (f : Paint → ℝ) (σ : Order21) (j : Hue) (A : Mask) : ℝ :=
  f (pattern A (some j) ∘ σ.symm)

theorem permute_slot (p : Cell) (A : Mask) (hp : p ∈ A) :
    pattern A none = pattern (A.erase p) (some p.1) ∘ Equiv.swap (some p) none := by
  funext x
  cases x with
  | none => simp [pattern]
  | some a =>
    by_cases ha : a = p
    · subst a
      simp [pattern,hp]
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by simpa) (by simp)]
      simp [pattern,ha]

theorem exchange_formula (f : Paint → ℝ) (p : Cell) (A : Mask) (hp : p ∈ A) :
    sqMass (fun σ => coefs f σ A) =
    sqMass (fun σ => linearCoefs f σ p.1 (A.erase p)) := by
  let τ : Order21 := Equiv.swap (some p) none
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  change coefs f σ A ^ 2 = linearCoefs f (σ * τ) p.1 (A.erase p) ^ 2
  unfold coefs linearCoefs
  rw [permute_slot p A hp, Equiv.Perm.mul_def]
  rfl

def separateCell (i : Fin 19) : Cell :=
  (⟨i.val/5, by omega⟩,⟨i.val%5, by omega⟩)

theorem separate_injective : Function.Injective separateCell := by
  intro a b h
  have h₁ := congrArg (fun p : Cell => p.1.val) h
  have h₂ := congrArg (fun p : Cell => p.2.val) h
  change a.val / 5 = b.val / 5 at h₁
  change a.val % 5 = b.val % 5 at h₂
  exact Fin.ext (by omega)

def testLine (g : Slot → Slot → ℝ) (σ : Order21) (j : Fin 19) : ℝ :=
  g (σ none) (σ (some (separateCell j)))

theorem pair_formula {p q : Cell} (hpq : p ≠ q) (g : Slot → Slot → ℝ) (j : Fin 19) :
    sqMass (fun σ : Order21 => g (σ (some p)) (σ (some q))) =
    sqMass (fun σ => testLine g σ j) := by
  let τ : Order21 := Equiv.swap (some p) none * Equiv.swap (some q) (some (separateCell j))
  have h₁ : τ none = some p := by
    simp [τ,Equiv.swap_apply_of_ne_of_ne]
  have h₂ : τ (some (separateCell j)) = some q := by
    unfold τ
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne]
    · simp [Ne.symm hpq]
    · simp
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  change g (σ (some p)) (σ (some q)) ^ 2 = testLine g (σ * τ) j ^ 2
  rw [testLine,Equiv.Perm.mul_apply σ τ,Equiv.Perm.mul_apply σ τ,h₁,h₂]

structure LocalTests (D : ℕ) (f : Paint → ℝ) (g : Slot → Slot → ℝ) : Prop where
  origin : f (fun _ => none) = D
  cshape : ∀ σ A, (parities A = ∅ → 1 ≤ coefs f σ A ^ 2) ∧
      (parities A ≠ ∅ → coefs f σ A = 0)
  vshape : ∀ σ j A, (parities A = {j} → 1 ≤ linearCoefs f σ j A ^ 2) ∧
      (parities A ≠ {j} → linearCoefs f σ j A = 0)
  pair : ∀ (σ : Order21) (p q : Cell), p ≠ q → parities {p,q} = ∅ →
    coefs f σ {p,q} = g (σ (some p)) (σ (some q))
  four : ∀ σ, Tests (coefs f σ) (linearCoefs f σ)
  separate : ∀ σ, ∀ y : Fin 19 → ℝ, (∑ j, y j ^ 2) ≤ 1 →
    0 ≤ (D : ℝ) + ∑ j, testLine g σ j * y j

def batch {D : ℕ} {f : Paint → ℝ} {g : Slot → Slot → ℝ}
    (h : LocalTests D f g) : Samples Order21 D where
  c := coefs f
  v := linearCoefs f
  u := testLine g
  four := h.four
  separate := h.separate
  origin := by
    intro σ
    have hp : pattern ∅ none ∘ σ.symm = (fun _ => none) := by
      funext x
      rw [Function.comp_apply]
      cases σ.symm x <;> simp [pattern]
    rw [coefs,hp,h.origin]
  czero σ A := (h.cshape σ A).2
  vzero σ j A := (h.vshape σ j A).2
  cfull σ A := (h.cshape σ A).1
  vfull σ j A := (h.vshape σ j A).1
  exchange := exchange_formula f
  pair := by
    intro A hA j
    obtain ⟨_,hh,hc⟩ := mem_filter.mp hA
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have he (σ : Order21) := h.pair σ p q hpq hh
    simp_rw [he]
    exact pair_formula hpq g j

theorem from_local {D d : ℕ} {f : Paint → ℝ} {g : Slot → Slot → ℝ}
    (h : LocalTests D f g) (ho : D % 2 = 1) (hd : d = 1024 * D) :
    311 ≤ D ∧ 318464 ≤ d :=
  ⟨odd_budget (batch h) ho, degree_two (batch h) ho hd⟩

end SignEnergy
