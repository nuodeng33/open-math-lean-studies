import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Invariant coefficients for a determinant twist and all elementary shears. -/

namespace KSAbel

open Function

variable {K V Q : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [DecidableEq Q] {n m : ℕ}

abbrev Alphabet (n : ℕ) (Q : Type*) := Fin n ⊕ Q
abbrev Table (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :=
  MultilinearMap (RingHom.id K) (fun _ : Fin m => V) K

variable (e : Alphabet n Q → V) (F : Table K V m)

def Shears : Prop :=
  ∀ (w : Fin m → Alphabet n Q) (a : Fin n) (v : Q),
    F (fun i => if w i = Sum.inl a then e (w i) + e (Sum.inr v) else e (w i)) =
      F (fun i => e (w i))

def PureFlip : Prop :=
  ∀ (u : Fin m → Fin n) (a : Fin n),
    F (fun i => if u i = a then -e (Sum.inl (u i)) else e (Sum.inl (u i))) =
      - F (fun i => e (Sum.inl (u i)))

omit [CharZero K] in
theorem kill_outer
    (hs : Shears e F) (w : Fin m → Alphabet n Q)
    (a : Fin n) (ha : ∀ i, w i ≠ Sum.inl a)
    (j : Fin m) (v : Q) (hv : w j = Sum.inr v) :
    F (fun i => e (w i)) = 0 := by
  let x : Fin m → V := fun i => e (w i)
  let w' := update w j (Sum.inl a)
  have ha' :
      (fun i => if w' i = Sum.inl a then e (w' i) + e (Sum.inr v) else e (w' i)) =
        update x j (e (Sum.inl a) + e (Sum.inr v)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [w']
    · simp [w', x, update_of_ne hi, ha i]
  have hb : (fun i => e (w' i)) = update x j (e (Sum.inl a)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [w']
    · simp [w', x, update_of_ne hi]
  have hx : update x j (e (Sum.inr v)) = x := by
    rw [← hv]
    exact update_eq_self _ _
  have mid := hs w' a v
  rw [ha', hb, F.map_update_add, hx] at mid
  exact add_left_cancel (mid.trans (add_zero _).symm)

theorem letters
    (hs : Shears e F) (hf : PureFlip e F) (w : Fin m → Alphabet n Q)
    (hne : F (fun i => e (w i)) ≠ 0) (a : Fin n) :
    ∃ j, w j = Sum.inl a := by
  by_contra! h
  have ht : ∀ j, ∃ b : Fin n, w j = Sum.inl b := by
    intro j
    cases h' : w j with
    | inl b => exact ⟨b, rfl⟩
    | inr v => exact (hne (kill_outer e F hs w a h j v h')).elim
  choose u hu using ht
  have hu' : ∀ j, u j ≠ a := by
    intro j eqa
    apply h j
    rw [hu j, eqa]
  have eq := hf u a
  simp only [hu', ite_false, ← hu] at eq
  have he := eq_neg_iff_add_eq_zero.mp eq
  rw [← two_mul] at he
  exact hne ((mul_eq_zero.mp he).resolve_left two_ne_zero)

theorem length_bound
    (hs : Shears e F) (hf : PureFlip e F) (w : Fin m → Alphabet n Q)
    (hne : F (fun i => e (w i)) ≠ 0) :
    n ≤ m := by
  choose f h using letters e F hs hf w hne
  have inj : Injective f := by
    intro a b eq
    exact Sum.inl.inj ((h a).symm.trans ((congrArg w eq).trans (h b)))
  simpa using Fintype.card_le_of_injective f inj

theorem full_word (G : Table K V n)
    (hs : Shears e G) (hf : PureFlip e G) (w : Fin n → Alphabet n Q)
    (hne : G (fun i => e (w i)) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, w i = Sum.inl (σ i) := by
  choose f h using letters e G hs hf w hne
  have inj : Injective f := by
    intro a b eq
    exact Sum.inl.inj ((h a).symm.trans ((congrArg w eq).trans (h b)))
  let τ := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨τ.symm, fun i => ?_⟩
  have hh := h (τ.symm i)
  change w (τ (τ.symm i)) = _ at hh
  simpa using hh

theorem uniquely_determined (G H : Table K V n)
    (gS : Shears e G) (gF : PureFlip e G)
    (hS : Shears e H) (hF : PureFlip e H)
    (coef : Equiv.Perm (Fin n) → K)
    (gperm : ∀ σ : Equiv.Perm (Fin n), G (fun i => e (Sum.inl (σ i))) =
      coef σ * G (fun i => e (Sum.inl i)))
    (hperm : ∀ σ : Equiv.Perm (Fin n), H (fun i => e (Sum.inl (σ i))) =
      coef σ * H (fun i => e (Sum.inl i)))
    (base : G (fun i => e (Sum.inl i)) = H (fun i => e (Sum.inl i)))
    (w : Fin n → Alphabet n Q) :
    G (fun i => e (w i)) = H (fun i => e (w i)) := by
  have match_word : ∀ σ : Equiv.Perm (Fin n), (∀ i, w i = Sum.inl (σ i)) →
      G (fun i => e (w i)) = H (fun i => e (w i)) := by
    intro σ hw
    simp_rw [hw]
    rw [gperm, hperm, base]
  by_cases hg : G (fun i => e (w i)) = 0
  · by_cases hh : H (fun i => e (w i)) = 0
    · exact hg.trans hh.symm
    · obtain ⟨σ,hσ⟩ := full_word e H hS hF w hh
      exact match_word σ hσ
  · obtain ⟨σ,hσ⟩ := full_word e G gS gF w hg
    exact match_word σ hσ

end KSAbel