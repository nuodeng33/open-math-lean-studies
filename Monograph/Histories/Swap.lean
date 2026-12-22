module

public import Histories.Repeated

/-! Moving a low product to its own height in the actual computation, retaining the output and both factor labels. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


variable {p : Poly} {V W : State} {a b d i j n : ℕ} {h : History}

/-- Neither operand of the extra product can use the immediately
preceding high generator with a nonzero coefficient. -/
theorem exchange (bd : Bound V d) (pos : 0<d) (ha : 0<a) (small : a+b ≤ 2*d)
    (run : Walk V [(d,d),(a,b)] W) : Walk V [(a,b),(d,d)] W := by
  obtain ⟨f,hf,g,hg,df,dg,_,run'⟩ := walk_cons_iff.mp run
  obtain ⟨x,hx,y,hy,dx,dy,ord,tail⟩ := walk_cons_iff.mp run'
  obtain rfl := walk_nil_iff.mp tail
  have prod : (f*g).natDegree = 2*d := by
    rw [degree_sum _ _ (by omega) (by omega),df,dg,two_mul]
  have high : d < (f*g).natDegree := by omega
  have h₁ := small_factor bd high hx (by omega)
  have h₂ := small_factor bd high hy (by omega)
  refine walk_cons_iff.mpr ⟨x,h₁,y,h₂,dx,dy,ord,walk_cons_iff.mpr ?_⟩
  refine ⟨f,Submodule.mem_sup_left hf,g,Submodule.mem_sup_left hg,df,dg,le_rfl,?_⟩
  rw [walk_nil_iff]
  unfold extend
  rw [sup_right_comm]

lemma doubles_last (d n : ℕ) :
    doubles d (n+1) = doubles d n ++ [(2^n*d,2^n*d)] := by
  induction n generalizing d with
  | zero => simp [doubles]
  | succ n ih =>
    rw [doubles,ih,doubles, List.cons_append,pow_succ,mul_assoc]

theorem move_one (hj : j<5) (ha : 0<a) (small : a+b ≤ 2*2^j)
    (run : Walk (inputs ℝ) (delayed (j+1) a b) W) :
    Walk (inputs ℝ) (delayed j a b) W := by
  have eq : delayed (j+1) a b =
      doubles 1 j ++ ([(2^j,2^j),(a,b)] ++ doubles (2^(j+1)) (5-(j+1))) := by
    rw [delayed,doubles_last,mul_one,List.append_assoc]
    rfl
  rw [eq] at run
  obtain ⟨V,left,body⟩ := walk_append_iff.mp run
  obtain ⟨U,mid,right⟩ := walk_append_iff.mp body
  have bd : Bound V (2^j) := by simpa [doubles_length] using left.bound inputs_bound
  have new := left.append ((exchange bd (by positivity) ha small mid).append right)
  rw [delayed,show 5-j=5-(j+1)+1 by omega,doubles]
  rw [pow_succ'] at new
  exact new

theorem move_to_height (ij : i ≤ j) (hj : j≤5) (ha : 0<a) (small : a+b ≤ 2*2^i)
    (run : Walk (inputs ℝ) (delayed j a b) W) : Walk (inputs ℝ) (delayed i a b) W := by
  induction j, ij using Nat.le_induction with
  | base => exact run
  | succ j h ih =>
    exact ih (by omega) (move_one (by omega) ha
      (small.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) h))) run)

def duplicate (i j : ℕ) : History := delayed j (2^(i-1)) (2^(i-1))

/-- A duplicate of degree 2^i originally performed after j doublings
can be moved directly next to the duplicated product. -/
theorem duplicate_adjacent (hi : 1 ≤ i) (ij : i ≤ j) (hj : j≤5)
    (pr : Reaches (inputs ℝ) (duplicate i j) p) :
    Reaches (inputs ℝ) (duplicate i i) p := by
  obtain ⟨W,run,hp⟩ := pr
  have eq : 2^(i-1) + 2^(i-1) = (2:ℕ)^i := by
    rw [←two_mul,←pow_succ',Nat.sub_add_cancel hi]
  exact ⟨W,move_to_height ij hj (by positivity) (eq.le.trans (by omega)) run,hp⟩

/-- The bound depends on the repeated height, not on how late the
second product of that height occurred. -/
theorem duplicate_bound (hi : 1 ≤ i) (ij : i ≤ j) (hj : j≤5) :
    Covered (delayPrice i) (Reaches (inputs ℝ) (duplicate i j)) := by
  have eq : 2^(i-1) + 2^(i-1) = (2:ℕ)^i := by
    rw [←two_mul,←pow_succ',Nat.sub_add_cancel hi]
  exact (delay_bound (ij.trans hj) (by positivity) eq.le).mono
    (fun _ pr => duplicate_adjacent hi ij hj pr)

theorem duplicate_table :
    ∀ i ∈ [1,2,3,4,5], ∀ j : ℕ, i ≤ j → j ≤ 5 →
      Covered (delayPrice i) (Tagged (duplicate i j)) ∧
      interior (closure (image (duplicate i j))) = ∅ := by
  intro i hi j ij hj
  have hpos : 1 ≤ i := by simp at hi; omega
  have hsmall : delayPrice i < 33 := by unfold delayPrice; split_ifs <;> decide
  have hc : Covered (delayPrice i) (Tagged (duplicate i j)) :=
    (duplicate_bound hpos ij hj).mono (fun _ hp => hp.1)
  exact ⟨hc,hc.no_interior hsmall⟩

end
end MultiplicationBudget.Histories
