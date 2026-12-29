import EndsLift

open Finset
noncomputable section
namespace EndCosts

def oneSeed (_ : Fin 1) : Row (Fin 1) := fun _ => 1

def twoSeed (a : Fin 3) (j : Fin 2) : ℤ :=
  if a = 0 then 1 else if a.val = j.val+1 then -1 else 0

def pick (i : Fin 2) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 2 else Equiv.swap 0 1

theorem one_pass (i : Fin 1) : ∃ e : Equiv.Perm (Fin 1), ∀ a,
    off i (oneSeed a) (-oneSeed (e a)) := by
  refine ⟨Equiv.refl _,?_⟩
  intro _ j h
  exact (h (Subsingleton.elim j i)).elim

theorem two_pass (i : Fin 2) : ∃ e : Equiv.Perm (Fin 3), ∀ a,
    off i (twoSeed a) (-twoSeed (e a)) := by
  refine ⟨pick i,?_⟩
  revert i
  unfold off
  decide

theorem one_missing (b : Fin 1) : -oneSeed b ≠ oneSeed 0 := by
  intro he
  have hc := congrFun he 0
  norm_num [oneSeed] at hc

theorem two_missing (b : Fin 3) : -twoSeed b ≠ twoSeed 0 := by
  have ht : ∀ a : Fin 3, ∃ j, (-twoSeed a) j ≠ twoSeed 0 j := by decide
  obtain ⟨j,hj⟩ := ht b
  exact fun h => hj (congrFun h j)

def minimal (k n : ℕ) : Prop :=
  (∀ (α ι : Type) [Fintype α] [Fintype ι] (v : α → Row ι),
     Fintype.card ι = k → Hidden v → n ≤ Fintype.card α) ∧
  ∃ (α ι : Type) (_fa : Fintype α) (_fi : Fintype ι) (v : α → Row ι),
    Fintype.card ι = k ∧ Fintype.card α = n ∧ Hidden v ∧ ∀ j, ∑ a, v a j = 0

theorem attain {α ι : Type} [Fintype α] [Fintype ι] {v : α → Row ι}
    (ht : Hidden v) {k n : ℕ} (hi : Fintype.card ι = k) (ha : Fintype.card α = n)
    (hk : 2 ≤ k) :
    ∃ (α ι : Type) (_fa : Fintype α) (_fi : Fintype ι) (v : α → Row ι),
      Fintype.card ι = k ∧ Fintype.card α = n ∧ Hidden v ∧ ∀ j, ∑ a, v a j = 0 :=
  ⟨α,ι,inferInstance,inferInstance,v,hi,ha,ht,zero_column ht (by omega)⟩

theorem odd_exact (n : ℕ) (hn : 0 < n) :
    minimal (2*n+1) (2^(2*n)) := by
  constructor
  · intro α ι _ _ v hc ht
    have h := lower ht (by omega)
    rwa [hc,Nat.add_sub_cancel] at h
  · have he : Even (Fintype.card (Fin (2*n))) := by simp
    have ht := build oneSeed he one_pass 0 one_missing
    refine attain ht ?_ ?_ ?_
    · simp [Nat.add_comm]
    · simp
    · omega

theorem even_exact (n : ℕ) : minimal (2*n+2) (3*2^(2*n)) := by
  constructor
  · intro α ι _ _ v hc ht
    have h := lower_even ht (by omega) (by rw [hc]; exact ⟨n+1,by omega⟩)
    rwa [hc,Nat.add_sub_cancel] at h
  · have he : Even (Fintype.card (Fin (2*n))) := by simp
    have ht := build twoSeed he two_pass 0 two_missing
    refine attain ht ?_ ?_ ?_
    · simp [Nat.add_comm]
    · simp
    · omega

theorem three : minimal 3 4 := odd_exact 1 (by decide)

theorem four : minimal 4 12 := even_exact 1

end EndCosts
end