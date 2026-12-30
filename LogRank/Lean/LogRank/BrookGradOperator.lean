module

public import LogRank.BrookGradWord

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

/-- A degree-preserving real-linear operation commuting with all partial derivatives
on the real-coefficient polynomial space. -/
structure ConstantOp (T : FieldOf I → FieldOf I) : Prop where
  within : ∀ {n : ℕ} {F : FieldOf I}, Within n F → Within n (T F)
  add : ∀ {n : ℕ} {F G : FieldOf I}, Within n F → Within n G → T (F+G) = T F + T G
  scale : ∀ {n : ℕ} {F : FieldOf I}, Within n F → ∀ c : ℝ, T ((c:ℂ) • F) = (c:ℂ) • T F
  commute : ∀ {n : ℕ} {F : FieldOf I}, Within n F → ∀ i : I, T (part i F) = part i (T F)

variable {T U : FieldOf I → FieldOf I}

theorem ConstantOp.id : ConstantOp (fun F : FieldOf I => F) :=
  ⟨fun h => h,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem ConstantOp.plus (ht : ConstantOp T) (hu : ConstantOp U) :
    ConstantOp (fun F => T F + U F) := by
  refine ⟨fun hf => (ht.within hf).add (hu.within hf),?_,?_,?_⟩
  · intro n F G hf hg
    rw [ht.add hf hg,hu.add hf hg,add_add_add_comm]
  · intro n F hf c
    rw [ht.scale hf,hu.scale hf,smul_add]
  intro n F hf i
  rw [ht.commute hf,hu.commute hf,part_add i (ht.within hf) (hu.within hf)]

theorem ConstantOp.smul (ht : ConstantOp T) (c : ℝ) :
    ConstantOp (fun F => (c:ℂ) • T F) := by
  refine ⟨fun hf => (ht.within hf).smul _,?_,?_,?_⟩
  · intro n F G hf hg
    rw [ht.add hf hg,smul_add]
  · intro n F hf e
    rw [ht.scale hf,smul_comm]
  intro n F hf i
  rw [ht.commute hf,part_smul i (ht.within hf)]

theorem ConstantOp.after (ht : ConstantOp T) (hu : ConstantOp U) :
    ConstantOp (fun F => T (U F)) := by
  refine ⟨fun hf => ht.within (hu.within hf),?_,?_,?_⟩
  · intro n F G hf hg
    rw [hu.add hf hg,ht.add (hu.within hf) (hu.within hg)]
  · intro n F hf c
    rw [hu.scale hf,ht.scale (hu.within hf)]
  intro n F hf i
  rw [hu.commute hf,ht.commute (hu.within hf)]

theorem ConstantOp.letter (i : I) : ConstantOp (part i) := by
  refine ⟨fun hf => (hf.part _).mono (Nat.sub_le _ _),
    fun hf hg => part_add _ hf hg,fun hf _ => part_smul _ hf _,?_⟩
  exact fun hf j => part_comm i j hf

theorem ConstantOp.word (x : Tape I n) : ConstantOp (wordPart x) := by
  induction n with
  | zero => exact ConstantOp.id
  | succ n ih =>
    have he : wordPart x = fun U => wordPart (Match.tail x) (part (x 0) U) :=
      funext fun _ => by rw [wordPart]
    rw [he]
    exact (ih _).after (.letter _)

theorem ConstantOp.sum (s : Finset J) {L : J → FieldOf I → FieldOf I}
    (hl : ∀ j ∈ s, ConstantOp (L j)) :
    ConstantOp (fun F => ∑ j ∈ s, L j F) := by
  refine ⟨fun hf => Within.sum s (fun j hj => (hl j hj).within hf),?_,?_,?_⟩
  · intro n F G hf hg
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => (hl j hj).add hf hg
  · intro n F hf c
    rw [Finset.smul_sum]
    exact sum_congr rfl fun j hj => (hl j hj).scale hf c
  intro n F hf i
  rw [part_sum i s (fun j hj => (hl j hj).within hf)]
  exact sum_congr rfl fun j hj => (hl j hj).commute hf i

end LogRank.Square.Fast.Brook
