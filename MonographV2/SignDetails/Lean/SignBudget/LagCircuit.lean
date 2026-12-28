module

public import SignBudget.LagRead

@[expose] public section

/-!
# The polynomial program producing all dyadic readings

Every linear combination of any earlier product is retained. In particular,
the entire family of positive or negative exponential weightings can use
one and the same program.
-/

set_option autoImplicit false
open Polynomial Finset
noncomputable section
namespace SignBudget.Lag

def drive (r : ℕ) (v : Registers Poly) :=
  C 1 - C (2-3*weight r)*v.d + C (1-3*weight r)*v.m

def circuit (r : ℕ) : ℕ → Registers Poly
  | 0 => ⟨X*X,0,fun _ => 0⟩
  | j+1 =>
    let v := circuit r j
    ⟨C 1-drive r v*drive r v,
      C (1/2)*v.m + C (weight r)*v.d + C (3/4*weight r)*v.hist r,
      fun s => match s with
        | 0 => 0
        | k+1 => v.d+C rate*v.hist k⟩

theorem eval_circuit (r j : ℕ) (x : ℝ) :
    (circuit r j).d.eval x = D r x j ∧
    (circuit r j).m.eval x = M r x j ∧
    ∀ s, ((circuit r j).hist s).eval x = T r x j s := by
  induction j with
  | zero =>
    simp [circuit,D,M,T,orbit,sq]
  | succ j ih =>
    obtain ⟨hd,hm,ht⟩ := ih
    refine ⟨?_,?_,?_⟩
    · simp only [circuit,drive,eval_sub,eval_add,eval_mul,eval_C,hd,hm,D_step,V]
      ring
    · simp only [circuit,eval_add,eval_mul,eval_C,hd,hm,ht,M_step]
      ring
    · intro s
      cases s with
      | zero => simp [circuit]
      | succ s => simp only [circuit,eval_add,eval_mul,eval_C,hd,ht,T_step]

structure Holds (r j : ℕ) (S : Pool) : Prop where
  cost : Built (j+1) S
  reg : ∀ i, i ≤ j → (circuit r i).d ∈ S
  avg : (circuit r j).m ∈ S
  hist : ∀ s, (circuit r j).hist s ∈ S

theorem circuit_built (r j : ℕ) : ∃ S, Holds r j S := by
  induction j with
  | zero =>
    refine ⟨_, Built.start.gate Built.start.x_mem Built.start.x_mem, ?_, ?_, ?_⟩
    · intro i hi
      have : i=0 := by omega
      subst i
      exact made _ _ _
    · exact Submodule.zero_mem _
    · intro _
      exact Submodule.zero_mem _
  | succ j ih =>
    obtain ⟨S,h⟩ := ih
    have h₀ := h.reg j le_rfl
    have h₁ : drive r (circuit r j) ∈ S :=
      S.add_mem (S.sub_mem (h.cost.const_mem _) (scale _ h₀)) (scale _ h.avg)
    refine ⟨_, h.cost.gate h₁ h₁, ?_, ?_, ?_⟩
    · intro i hi
      by_cases e : i = j+1
      · subst i
        exact Submodule.sub_mem _ (old (h.cost.const_mem _) _ _) (made _ _ _)
      exact old (h.reg i (by omega)) _ _
    · exact old (S.add_mem (S.add_mem (scale (1/2) h.avg) (scale _ h₀))
        (scale _ (h.hist r))) _ _
    · intro s
      cases s with
      | zero => exact Submodule.zero_mem _
      | succ s => exact old (S.add_mem h₀ (scale _ (h.hist s))) _ _

def polyA (r L k : ℕ) : Poly :=
  C 1 + ∑ j ∈ range (L+1), C (ratio k ^ j) * (C 1-(circuit r j).d)

def polyB (r L k : ℕ) : Poly :=
  ∑ j ∈ range (L+1), C ((ratio k)⁻¹ ^ j) * (circuit r j).d

theorem eval_A (r L k : ℕ) (x : ℝ) :
    (polyA r L k).eval x = readingA r L k x := by
  simp only [polyA,readingA,R,eval_add,eval_finsetSum,eval_C]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_sub,eval_C,eval_C,(eval_circuit r i x).1]

theorem eval_B (r L k : ℕ) (x : ℝ) :
    (polyB r L k).eval x = readingB r L k x := by
  rw [polyB,readingB,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,(eval_circuit r i x).1]

theorem Holds.memA {r L : ℕ} {S : Pool} (h : Holds r L S) (k : ℕ) :
    polyA r L k ∈ S := by
  apply S.add_mem (h.cost.const_mem _)
  apply S.sum_mem
  intro i hi
  exact scale _ (S.sub_mem (h.cost.const_mem _) (h.reg i (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem Holds.memB {r L : ℕ} {S : Pool} (h : Holds r L S) (k : ℕ) :
    polyB r L k ∈ S := by
  apply S.sum_mem
  intro i hi
  exact scale _ (h.reg i (Nat.le_of_lt_succ (mem_range.mp hi)))


end SignBudget.Lag
