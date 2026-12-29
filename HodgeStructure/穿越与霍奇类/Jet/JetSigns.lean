import JetUniform

namespace JetChoices

open Finset

variable {ι K L : Type} [Fintype ι] [DecidableEq ι] [Field K]
variable [AddCommGroup L]

abbrev Tensor (ι L : Type) [AddCommGroup L] :=
  MultilinearMap (RingHom.id ℤ) (fun _ : ι => L) ℤ

def weight (T : Tensor ι L) (e f : L) (s : ι → Bool) :=
  T (fun i => if s i then e else f)

theorem telescope (T : Tensor ι L) (e f : L) :
    ∑ s, weight T e f s = T (fun _ => e+f) := by
  have H := T.map_sum (α := fun _ => Bool) (fun _ s => if s then e else f)
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at H
  exact H.symm

theorem transfer {G : Type} [TopologicalSpace G] (D : Data ι K G) (w : ℤ)
    (c : ℤ → ℤ) (hc : ∀ k, 0 < c k)
    (h : ∀ k, Pass D k ↔ 0 < c k * w) :
    1 ≤ w ∧ ∀ k, Pass D k := by
  obtain ⟨k,hk⟩ := actual D
  have hw := pos_of_mul_pos_right ((h k).mp hk) (hc k).le
  exact ⟨by omega,fun j => (h j).mpr (mul_pos (hc j) hw)⟩

structure Family (ι K L : Type) [Fintype ι] [DecidableEq ι] [Field K]
    [AddCommGroup L] (G : (ι → Bool) → Type) [∀ s, TopologicalSpace (G s)]
    (T : Tensor ι L) (e f : L) where
  data : ∀ s, Data ι K (G s)
  c : (ι → Bool) → ℤ → ℤ
  pos : ∀ s k, 0 < c s k
  identity : ∀ s k, Pass (data s) k ↔ 0 < c s k * weight T e f s

variable {G : (ι → Bool) → Type} [∀ s, TopologicalSpace (G s)]
  {T : Tensor ι L} {e f : L}

theorem full (F : Family ι K L G T e f) (s : ι → Bool) :
    1 ≤ weight T e f s ∧ ∀ k, Pass (F.data s) k :=
  transfer _ _ _ (F.pos s) (F.identity s)

theorem total (F : Family ι K L G T e f) :
    (2 : ℤ)^(Fintype.card ι) ≤ T (fun _ => e+f) := by
  rw [← telescope]
  have h := sum_le_sum (s := univ) (f := fun _ : ι → Bool => (1:ℤ))
    (fun s _ => (full F s).1)
  simpa using h

theorem tight (F : Family ι K L G T e f) :
    T (fun _ => e+f) = (2 : ℤ)^(Fintype.card ι) ↔
    ∀ s, weight T e f s = 1 := by
  rw [← telescope]
  constructor
  · intro h s
    by_contra hn
    have he := sum_lt_sum (s := univ) (f := fun _ : ι → Bool => (1:ℤ))
      (g := weight T e f) (fun t _ => (full F t).1)
      ⟨s,mem_univ _,lt_of_le_of_ne (full F s).1 (Ne.symm hn)⟩
    rw [h] at he
    simp at he
  · intro h
    simp [h]

theorem central21 {G : (Fin 21 → Bool) → Type}
    [∀ s, TopologicalSpace (G s)] {A : Tensor (Fin 21) L} (F : Family (Fin 21) K L G A e f) :
    2097152 ≤ A (fun _ => e+f) ∧ ∀ k s, Pass (F.data s) k :=
  ⟨by simpa using total F, fun k s => (full F s).2 k⟩

end JetChoices
