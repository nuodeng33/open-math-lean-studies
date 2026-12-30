import KSFinalCuPrimes

namespace KSFinal
namespace CarrierUnion

open Finset

variable {T J : Type*} {P : J → Type*}
  [Fintype T] [Fintype J] [DecidableEq J] [∀ j, Fintype (P j)]

abbrev Grid (T : Type*) {J : Type*} (P : J → Type*) := T × (∀ j, P j)

namespace Tags

open scoped Classical
variable (a : Tags (Grid T P)) (task : J → T)

noncomputable def target (t : T) : ℤ :=
  a.bucket (fun x => x.1 = t)

noncomputable def key (j : J) (s : P j) : ℤ :=
  a.bucket (fun x => x.1 = task j ∧ x.2 j = s)

theorem target_pos [∀ j, Nonempty (P j)] (t : T) : 0 < a.target t :=
  a.bucket_pos _ (x := (t,fun _ => Classical.choice inferInstance)) rfl

theorem key_pos [∀ j, Nonempty (P j)] (j : J) (s : P j) : 0 < a.key task j s := by
  let g : ∀ j, P j := fun j => Classical.choice inferInstance
  exact a.bucket_pos _ (x := (task j,Function.update g j s))
    ⟨rfl,by simp⟩

theorem distinct [∀ j, Nonempty (P j)] : Function.Injective a.target := by
  intro t u e
  by_contra ne
  let x : Grid T P := (t,fun _ => Classical.choice inferInstance)
  have pos : ¬ (a.p x : ℤ) ∣ a.target t := a.detects _ (x := x) rfl
  rw [e] at pos
  exact pos (a.vanishes _ (x := x) ne)

theorem total (j : J) : ∑ s, a.key task j s = a.target (task j) := by
  unfold key target bucket
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : x.1 = task j
  · simp [h]
  simp [h]

/-- If the sum is the target then one full row must have nonzero net
coefficient at every slot, regardless of repetitions and cancellations. -/
theorem full_row [∀ j, Nonempty (P j)] (t : T) (z : ∀ j, P j → ℤ)
    (h : ∑ j, ∑ s, z j s * a.key task j s = a.target t) :
    ∃ j, task j = t ∧ ∀ s, z j s ≠ 0 := by
  by_contra! no
  have missing : ∀ j, ∃ s, task j = t → z j s = 0 := by
    intro j
    by_cases e : task j = t
    · obtain ⟨s,hs⟩ := no j e
      exact ⟨s,fun _ => hs⟩
    exact ⟨Classical.choice inferInstance,fun y => False.elim (e y)⟩
  choose c m using missing
  let x : Grid T P := (t,c)
  have nonzero : ¬ (a.p x : ℤ) ∣ a.target t := a.detects _ (x := x) rfl
  apply nonzero
  rw [← h]
  apply dvd_sum
  intro j _
  apply dvd_sum
  intro s _
  by_cases zero : z j s = 0
  · rw [zero,zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply a.vanishes
  rintro ⟨eq,es⟩
  change c j = s at es
  subst s
  exact zero (m _ eq.symm)

end Tags

end CarrierUnion
end KSFinal
