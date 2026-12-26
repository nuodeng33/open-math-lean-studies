module

public import TaperedConstruction.Build

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι : Type*} {V W : Bank ι} {P : Formal ι} {r n k : ℕ}

def geom (P : Formal ι) (n : ℕ) := ∑ j ∈ Finset.range n, P^j

lemma geom_double (P : Formal ι) (n : ℕ) :
    geom P (n+n) = geom P n + P^n * geom P n := by
  simp only [geom,Finset.sum_range_add,pow_add,Finset.mul_sum]

lemma geom_succ (P : Formal ι) (n : ℕ) : geom P (n+1) = geom P n + P^n :=
  Finset.sum_range_succ _ _

lemma geom_degree (P : Formal ι) (n : ℕ) : (geom P n).natDegree ≤ n * P.natDegree :=
  natDegree_sum_le_of_forall_le _ _ (fun _ hj =>
    natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj).le))

theorem fast_double (hp : P^n ∈ V) (hg : geom P n ∈ V)
    (h : (n+n)*P.natDegree ≤ r) :
    ∃ W, Build r V 2 W ∧ P^(n+n) ∈ W ∧ geom P (n+n) ∈ W := by
  have b₁ : (P^n*P^n).natDegree ≤ r := by rw [←pow_add]; exact natDegree_pow_le.trans h
  have b₂ : (P^n*geom P n).natDegree ≤ r := by
    rw [Nat.add_mul] at h
    exact (natDegree_mul_le ..).trans
      ((Nat.add_le_add natDegree_pow_le (geom_degree P n)).trans h)
  let U := adjoin V (P^n*P^n)
  have hu : Build r V 1 U := .gate hp hp b₁
  have hw : Build r U 1 (adjoin U (P^n*geom P n)) := .gate (hu.include hp) (hu.include hg) b₂
  refine ⟨_,hu.then_do hw,?_,?_⟩
  · rw [pow_add]
    exact hw.include (new_mem _ _)
  · rw [geom_double]
    exact Submodule.add_mem _ (hw.include (hu.include hg)) (new_mem _ _)

/-- Binary powering together with the geometric sum. The degree cap holds for
all intermediate products, even for exponent zero. -/
theorem fast (one : (1 : Formal ι) ∈ V) (hp : P ∈ V) (hk : n ≤ 2^k)
    (h : n*P.natDegree ≤ r) :
    ∃ W, Build r V (3*k) W ∧ P^n ∈ W ∧ geom P n ∈ W := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hk
    interval_cases n
    · exact ⟨V,by rw [Nat.mul_zero]; exact .stay _, by simpa, by simp [geom]⟩
    · exact ⟨V,by rw [Nat.mul_zero]; exact .stay _, by simpa, by simpa [geom]⟩
  | succ k ih =>
    let j := n/2
    have h₁ : j ≤ 2^k := by rw [pow_succ] at hk; unfold j; omega
    have h₂ : j+j ≤ n := by unfold j; omega
    have h₃ := (Nat.mul_le_mul_right P.natDegree h₂).trans h
    obtain ⟨U,hu,hp',hg'⟩ := ih h₁ ((Nat.mul_le_mul_right _ (show j ≤ n by omega)).trans h)
    obtain ⟨W,hw,hp'',hg''⟩ := fast_double hp' hg' h₃
    rcases (show n = j+j ∨ n = (j+j)+1 by unfold j; omega) with he|he
    · rw [he]
      exact ⟨W,.merge hu hw (by omega),hp'',hg''⟩
    rw [he] at h ⊢
    have b : (P^(j+j) * P).natDegree ≤ r := by rw [←pow_succ]; exact natDegree_pow_le.trans h
    have hz : Build r W 1 (adjoin W (P^(j+j) * P)) :=
      .gate hp'' (hw.include (hu.include hp)) b
    rw [pow_succ,geom_succ]
    exact ⟨_,.merge (hu.then_do hw) hz (by omega),new_mem _ _,hz.include (W.add_mem hg'' hp'')⟩

structure Base (V : Bank ι) : Prop where
  one : (1 : Formal ι) ∈ V
  x : X ∈ V

theorem Base.start : Base (BudgetAsymptotics.Circuit.start (Weights ι)) :=
  ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩

theorem Base.transport (h : Base V) (le : V ≤ W) : Base W :=
  ⟨le h.one,le h.x⟩

theorem Base.power (h : Base V) (hn : n ≤ r) (hr : r ≤ 2^k) :
    ∃ W, Build r V (3*k) W ∧ X^n ∈ W := by
  obtain ⟨W,hw,hp,_⟩ := fast h.one h.x (hn.trans hr) (by simpa)
  exact ⟨W,hw,hp⟩

end
end MultiplicationBudget.TaperedConstruction
