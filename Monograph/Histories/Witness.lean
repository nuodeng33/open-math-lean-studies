module

public import Histories.Match
public import Histories.Reorder

/-! Non-vacuity, overlap and an explicit check of the duplicate bounds. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section


variable {h : History} {V : State} {ds : Degrees} {d i j : ℕ}

/-- The monomial with the terminal degree can be read in every strict
schedule, by using precisely the recorded operands. -/
theorem pure_run (s : Strict ds h) (nz : peak ds ∈ ds)
    (mem : ∀ k ∈ ds, (X^k : Poly) ∈ V) :
    Reaches V h (X^(terminal ds h)) := by
  induction h generalizing ds V with
  | nil => exact ⟨_,.nil _,mem _ nz⟩
  | cons t h ih =>
    rcases t with ⟨a,b⟩
    rw [Strict] at s
    have ha := mem _ s.1.2.2.1
    have hb := mem _ s.1.2.2.2.1
    let U := extend V (X^a*X^b)
    have mem' : ∀ k ∈ extendDegrees ds a b, (X^k : Poly) ∈ U := by
      intro k hk
      rcases List.mem_append.mp hk with prev|last
      · exact Submodule.mem_sup_left (mem k prev)
      · rw [List.mem_singleton.mp last,pow_add]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have peak' : peak (extendDegrees ds a b) ∈ extendDegrees ds a b := by
      rw [peak_next]; simp [extendDegrees]
    obtain ⟨W,rest,hp⟩ := ih s.2 peak' mem'
    exact ⟨W,walk_cons_iff.mpr ⟨_,ha,_,hb,natDegree_X_pow _,natDegree_X_pow _,s.1.2.1,rest⟩,hp⟩

theorem catalogue_witness (hh : h ∈ catalogue) : Tagged h (X^32) := by
  obtain ⟨_,s,top⟩ := catalogue_iff.mp hh
  have m : ∀ k ∈ ([0,1] : List ℕ), (X^k : Poly) ∈ inputs ℝ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro k (rfl|rfl) <;> apply Submodule.subset_span <;> simp
  have run := pure_run s (by decide) m
  rw [top] at run
  exact ⟨run,natDegree_X_pow _⟩

theorem powers_preserved (hd : (X^d : Poly)∈V) (n : ℕ) :
    ∃ W, Walk V (doubles d n) W ∧ ∀ k ≤ n, (X^(2^k*d) : Poly) ∈ W := by
  induction n generalizing V d with
  | zero =>
    refine ⟨_,.nil _,?_⟩
    intro k hk
    simpa [Nat.eq_zero_of_le_zero hk] using hd
  | succ n ih =>
    let U := extend V (X^d * X^d)
    have hu : (X^(2*d) : Poly) ∈ U := by
      rw [two_mul,pow_add]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨W,rest,hw⟩ := ih hu
    refine ⟨W,walk_cons_iff.mpr ⟨_,hd,_,hd,natDegree_X_pow _,natDegree_X_pow _,le_rfl,rest⟩,?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [pow_zero,one_mul]
      exact rest.le (Submodule.mem_sup_left hd)
    | succ k =>
      rw [pow_succ,mul_assoc]
      exact hw k (by omega)

theorem duplicate_witness (hi : 1 ≤ i) (ij : i ≤ j) (hj : j ≤ 5) :
    Tagged (duplicate i j) (X^32) := by
  have mem : (X^1 : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
  obtain ⟨V,left,powers⟩ := powers_preserved mem j
  simp only [mul_one] at powers
  let a : Poly := X^(2^(i-1))
  have ha : a∈V := powers (i-1) (by omega)
  let U := extend V (a*a)
  have hu : (X^(2^j) : Poly) ∈ U := Submodule.mem_sup_left (powers _ le_rfl)
  obtain ⟨W,tail,hw⟩ := powers_preserved hu (5-j)
  have e : 2^(5-j)*2^j = (32:ℕ) := Nat.pow_sub_mul_pow 2 hj
  have hp := hw _ le_rfl
  rw [e] at hp
  exact ⟨⟨_,left.append (walk_cons_iff.mpr
    ⟨a,ha,a,ha,natDegree_X_pow _,natDegree_X_pow _,le_rfl,tail⟩),hp⟩,natDegree_X_pow _⟩

theorem costs_four :
    charge [0,1,2,3,4] 4 4 = 3 ∧ charge [0,1,2,3,4,8] 8 8 = 7 ∧
    charge [0,1,2,3,4,8,16] 16 16 = 10 ∧
    price [0,1,2,3,4] (doubles 4 3) = 28 := by decide +kernel

theorem duplicate_prices :
    [1,2,3,4,5].map delayPrice = [25,28,31,32,32] := by decide

/-- Equal pivot degrees need not mean equal histories. -/
def alternate : History := [(1,1),(2,2),(4,4),(4,8),(8,8),(16,16)]

theorem alternate_example :
    (alternate.map (fun t => t.1+t.2)) = (labels .square16).map (fun t => t.1+t.2) ∧
    alternate ∉ mainLabels ∧ Tagged alternate (X^32) ∧ Tagged (labels .square16) (X^32) ∧
    Covered 32 (Tagged alternate) ∧ interior (closure (image alternate))=∅ := by
  have ha : alternate ∈ catalogue := (table_iff.mp (by decide : (alternate,32) ∈ table)).1
  have hb : labels .square16 ∈ catalogue :=
    (table_iff.mp (by decide : (labels .square16,33) ∈ table)).1
  exact ⟨rfl,by decide,catalogue_witness ha,catalogue_witness hb,strict_excluded ha (by decide)⟩

end
end MultiplicationBudget.Histories
