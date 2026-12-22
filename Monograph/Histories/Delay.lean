module

public import Histories.Cut

/-! Dropping redundant gates and locating the sole exceptional step in a run of six products. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


def Five (p : Poly) : Prop := Reaches (inputs ℝ) (doubles 1 5) p

theorem five_bound : Covered 25 Five :=
  strict_bound (by decide : Strict [0,1] (doubles 1 5))

def delayed (j a b : ℕ) : History := doubles 1 j ++ (a,b)::doubles (2^j) (5-j)

def Delay (h : History) : Prop :=
  ∃ j a b : ℕ, j ≤ 5 ∧ 0 < a ∧ a ≤ b ∧ a+b ≤ 2^j ∧ h = delayed j a b

variable {p f g : Poly} {V U W : State} {l r h : History}

theorem Reaches.five (pr : Reaches (inputs ℝ) h p)
    (deg : p.natDegree=32) (len : h.length ≤ 5) : Five p := by
  have power := remaining_bound pr.computes 1 inputs_bound
  have full : h.length=5 := by
    by_contra h'
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show h.length<5 by omega)
    omega
  have eq := forced pr inputs_bound (by rw [full,deg]; decide)
  rw [full] at eq
  rw [eq] at pr
  exact pr

/-- The original labels away from the deleted product are retained. -/
theorem remove_redundant (left : Walk V l U)
    (right : Reaches (extend U (f*g)) r p) (red : f*g∈U) : Reaches V (l++r) p := by
  have le : extend U (f*g) ≤ U := sup_le le_rfl (Submodule.span_le.mpr (by simpa using red))
  obtain ⟨W,tail,mem⟩ := right.mono le
  exact ⟨W,left.append tail,mem⟩

theorem Reaches.bound (pr : Reaches V h p) {d : ℕ} (bd : Bound V d) :
    p.natDegree ≤ 2^h.length*d := remaining_bound pr.computes d bd

theorem prefix_forced (left : Walk (inputs ℝ) l U)
    (right : Reaches (extend U (f*g)) r p) (deg : p.natDegree=32)
    (len : l.length+r.length=5) (low : ∃ z∈U, f.natDegree+g.natDegree ≤ natDegree z) :
    l=doubles 1 l.length ∧ r=doubles (2^l.length) r.length := by
  obtain ⟨m,hm,sm⟩ := low
  have pow : 2^r.length*2^l.length = 32 := by
    rw [←pow_add,show r.length+l.length=5 by omega]
    decide
  have bd : Bound U (2^l.length) := by simpa using left.bound inputs_bound
  have dg := (natDegree_mul_le (p:=f) (q:=g)).trans sm
  constructor
  · by_contra bad
    have short : Bound U (2^l.length-1) := by
      intro x hx
      by_contra! hi
      exact bad (forced ⟨U,left,hx⟩ inputs_bound (by omega))
    have h₁ := right.bound (short.extend_one (dg.trans (short _ hm)))
    have h₂ := Nat.mul_lt_mul_of_pos_left
      (show 2^l.length-1 < 2^l.length from Nat.sub_lt (by positivity) (by decide))
      (by positivity : 0 < 2^r.length)
    omega
  · exact forced right (bd.extend_one (dg.trans (bd _ hm))) (by rw [pow,deg])

theorem Cut.classify (cut : Cut (inputs ℝ) h p) (deg : p.natDegree=32) (len : h.length=6) :
    Five p ∨ Delay h := by
  obtain ⟨l,r,U,f,g,eq,left,hf,hg,ord,right,extra⟩ := cut
  rw [eq,List.length_append,List.length_cons] at len
  rcases extra with low|⟨rfl,mem⟩
  · by_cases red : f*g∈U
    · exact .inl ((remove_redundant left right red).five deg (by rw [List.length_append]; omega))
    have pos : 0 < f.natDegree := by
      by_contra! h0
      apply red
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0),←smul_eq_C_mul]
      exact U.smul_mem _ hg
    obtain ⟨pure,tail⟩ := prefix_forced left right deg (by omega) low
    obtain ⟨m,hm,small⟩ := low
    have lim := (left.bound inputs_bound) m hm
    refine .inr ⟨l.length,_,_,by omega,pos,ord,small.trans (by simpa using lim),?_⟩
    unfold delayed
    rw [eq,show 5-l.length=r.length by omega]
    exact congrArg₂ List.append pure (congrArg (List.cons _) tail)
  · exact .inl (Reaches.five ⟨U,left,mem⟩ deg (by omega))

theorem alternatives (pr : Tagged h p) (len : h.length≤6) :
    h∈catalogue ∨ Five p ∨ Delay h := by
  rcases len.eq_or_lt with eq|lt
  · exact (inspect pr eq).imp_right (fun c => c.classify pr.2 eq)
  · exact .inr (.inl (pr.1.five pr.2 (by omega)))

end
end MultiplicationBudget.Histories
