module

public import LogRank.AffineTests

/-! A Boolean map on the entire dictionary cube preserving
parallelograms is a constant or reads one fixed symbol, possibly
reversing its bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}
variable {u : X → Bool} {c : Bool}

variable {Q : Type} {L : (Q → Bool) → Bool}

def flatWord (Q : Type) (b : Bool) : Q → Bool := fun _ => b

def LocalLaw (L : (Q → Bool) → Bool) :=
  Preserves (fun (D : Q → Bool) q => D q) L

theorem endpoint (hl : LocalLaw L) (D : Q → Bool) :
    bit (L D) + bit (L (fun q => !D q)) =
      bit (L (flatWord Q false)) + bit (L (flatWord Q true)) := by
  apply hl
  intro j
  unfold Quad
  cases h : D j <;> simp [flatWord,bit,h]

theorem force_same {v w a : Bool} (h : bit v+bit w=bit a+bit a) : v = a := by
  cases v <;> cases w <;> cases a <;> norm_num [bit] at *

theorem constant_law (hl : LocalLaw L)
    (hc : L (flatWord Q false) = L (flatWord Q true)) (D : Q → Bool) :
    L D = L (flatWord Q false) := by
  have he := endpoint hl D
  rw [← hc] at he
  exact force_same he

theorem detect [Fintype Q] [DecidableEq Q] (hl : LocalLaw L)
    (hn : L (flatWord Q false) ≠ L (flatWord Q true)) :
    ∃ q : Q, L (fun j => decide (j = q)) ≠ L (flatWord Q false) := by
  by_contra! he
  let ind := fun (T : Finset Q) (q : Q) => decide (q ∈ T)
  have ht (T : Finset Q) : L (ind T) = L (flatWord Q false) := by
    induction T using Finset.induction_on with
    | empty => exact congrArg L (funext fun j => by simp [ind,flatWord])
    | @insert q T hq ih =>
      have h := hl (ind (insert q T)) (flatWord Q false) (ind T)
        (fun j => decide (j = q)) (fun j => by
          by_cases hj : j = q
          · subst j; simp [Quad,ind,flatWord,hq,bit]
          simp [Quad,ind,flatWord,hj])
      unfold Quad at h
      rw [ih,he] at h
      exact bit_inj (add_right_cancel h)
  exact hn ((ht univ).symm.trans (congrArg L (funext fun j => by simp [ind,flatWord])))

theorem pin_agrees {a e v w : Bool} (hn : e ≠ a)
    (h : bit v+bit a = bit w+bit e) : v = e := by
  cases a <;> cases e <;> cases v <;> cases w <;> norm_num [bit] at *

theorem local_pin [Fintype Q] (hl : LocalLaw L)
    (hn : L (flatWord Q false) ≠ L (flatWord Q true)) :
    ∃ q : Q, ∀ D, L D = L (flatWord Q (D q)) := by
  classical
  obtain ⟨q,he⟩ := detect hl hn
  have hv (D : Q → Bool) (hd : D q = true) : L D = L (fun j => decide (j = q)) := by
    apply pin_agrees (w := L (fun j => D j && decide (j ≠ q))) he
    apply hl
    intro j
    by_cases hj : j = q
    · subst j; simp [Quad,flatWord,hd,bit]
    simp [Quad,flatWord,hj]
  refine ⟨q,fun D => ?_⟩
  cases hd : D q
  · have h := endpoint hl D
    rw [hv (fun j => !D j) (by simp [hd]),← hv (flatWord Q true) rfl] at h
    exact bit_inj (add_right_cancel h)
  exact (hv D hd).trans (hv _ rfl).symm

end LogRank.Literals
