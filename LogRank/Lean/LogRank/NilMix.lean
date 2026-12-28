module

public import LogRank.SquareSlotExchange
public import LogRank.JetAdvLift

/-! Permutation invariance and letter multiplicities in products of contracted moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Matrix Jet Square

variable {Z : Type} {d : ℕ} {u v : Key Z d → ℝ}

private theorem peek_perm (hv : central v) {a b : List Z} (h : a.Perm b) :
    peek v a = peek v b := by
  by_cases ha : a.length ≤ d
  · have hb : b.length ≤ d := h.length_eq ▸ ha
    exact (peek_val v ⟨a, ha⟩).trans
      ((hv ⟨a, ha⟩ ⟨b, hb⟩ h).trans (peek_val v ⟨b, hb⟩).symm)
  simp [peek, ← h.length_eq, ha]

private theorem split_perm {a b : List Z} (h : a.Perm b) (f : List Z → List Z → ℝ)
    (hf : ∀ p q x y, p.Perm q → x.Perm y → f p x = f q y) :
    splitSum a f = splitSum b f := by
  induction h generalizing f with
  | nil => rfl
  | cons z _ ih =>
    rw [splitSum, splitSum]
    congr 1
    · exact ih _ fun p q x y hp hx => hf _ _ _ _ (hp.cons z) hx
    · exact ih _ fun p q x y hp hx => hf _ _ _ _ hp (hx.cons z)
  | swap z w l =>
    have hl (p q : List Z) : f (w :: z :: p) q = f (z :: w :: p) q :=
      hf _ _ _ _ (List.Perm.swap _ _ _) (List.Perm.refl _)
    have hr (p q : List Z) : f p (w :: z :: q) = f p (z :: w :: q) :=
      hf _ _ _ _ (List.Perm.refl _) (List.Perm.swap _ _ _)
    simp only [splitSum, hl, hr]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ f hf).trans (ih₂ f hf)

theorem central_mix [Fintype Z] (hu : central u) (hv : central v) :
    central (mix u v) := by
  intro a b h
  rw [mix_read, mix_read]
  exact split_perm h _ fun _ _ _ _ hp hq => congrArg₂ (· * ·) (peek_perm hu hp) (peek_perm hv hq)

theorem central_mixChain [Fintype Z] {s : ℕ} (x : Fin s → Key Z d → ℝ)
    (hx : ∀ j, central (x j)) : central (mixChain x) := by
  induction s with
  | zero =>
    rw [mixChain]
    exact central_of_span (Submodule.subset_span ⟨0, eval_zero Z d⟩)
  | succ s ih =>
    rw [mixChain]
    exact central_mix (hx 0) (ih _ fun j => hx j.succ)

variable [DecidableEq Z]

def Bounded (s : ℕ) (v : Key Z d → ℝ) : Prop :=
  ∀ a, v a ≠ 0 → ∀ i, a.val.count i ≤ s

private theorem split_count (i : Z) (l : List Z) (f : List Z → List Z → ℝ)
    (hf : splitSum l f ≠ 0) :
    ∃ a b, f a b ≠ 0 ∧ l.count i = a.count i + b.count i := by
  induction l generalizing f with
  | nil => exact ⟨[], [], hf, by simp⟩
  | cons z l ih =>
    rw [splitSum] at hf
    by_cases h : splitSum l (fun a b => f (z :: a) b) = 0
    · rw [h, zero_add] at hf
      obtain ⟨a, b, he, hc⟩ := ih _ hf
      refine ⟨a, z :: b, he, ?_⟩
      simp only [List.count_cons]
      omega
    obtain ⟨a, b, he, hc⟩ := ih _ h
    refine ⟨z :: a, b, he, ?_⟩
    simp only [List.count_cons]
    omega

theorem Bounded.peek {s : ℕ} (hv : Bounded s v) {a : List Z}
    (ha : Jet.peek v a ≠ 0) (i : Z) : a.count i ≤ s := by
  unfold Jet.peek at ha
  split at ha
  · exact hv _ ha i
  · contradiction

variable [Fintype Z]

theorem Bounded.mix {s t : ℕ} (hu : Bounded s u) (hv : Bounded t v) :
    Bounded (s + t) (Jet.mix u v) := by
  intro a ha i
  rw [mix_read] at ha
  obtain ⟨x, y, he, hc⟩ := split_count i a.val _ ha
  rw [hc]
  exact Nat.add_le_add (hu.peek (left_ne_zero_of_mul he) i)
    (hv.peek (right_ne_zero_of_mul he) i)

theorem bounded_mixChain {s : ℕ} (x : Fin s → Key Z d → ℝ)
    (hx : ∀ j, Bounded 1 (x j)) : Bounded s (mixChain x) := by
  induction s with
  | zero =>
    rw [mixChain]
    intro a ha i
    have he : a = Jet.empty Z d := by
      by_contra h
      exact ha (by simp [Jet.one, h])
    simp [he, Jet.empty]
  | succ s ih =>
    rw [mixChain]
    simpa only [Nat.add_comm 1] using (hx 0).mix (ih _ fun j => hx j.succ)

theorem Bounded.hankel {s : ℕ} (hb : Bounded s v) (c : Key Z d → ℝ) :
    Bounded s (Square.hankel v *ᵥ c) := by
  intro a ha i
  by_contra hi
  apply ha
  rw [mulVec, dotProduct]
  refine sum_eq_zero fun b _ => ?_
  suffices he : Square.hankel v a b = 0 by rw [he, zero_mul]
  rw [Square.hankel, of_apply]
  split
  · rfl
  rcases le_or_gt (a.val.length + b.val.length) d with hl | hl
  · refine (merge_read a b hl v).trans ?_
    by_contra h
    have hh := hb _ h i
    change (a.val ++ b.val).count i ≤ s at hh
    rw [List.count_append] at hh
    omega
  exact merge_zero_long a b hl v

theorem bounded_measure (hc : Square.central v) (hb : Bounded 1 v) (B : Square.Op Z d)
    {s : ℕ} (y : Fin s → Key Z d) :
    let u := Square.mixChain (fun i => (Square.hankel v * B).col (y i))
    Square.central u ∧ Bounded s u := by
  exact ⟨central_mixChain _ (fun i => hc.hankel (B.col (y i))),
    bounded_mixChain _ (fun i => hb.hankel (B.col (y i)))⟩

end LogRank.NilTest
