import BranchPrym.Plane

/-! Integral certificates for detection of a nonconstant label on all rational points. -/
namespace BranchPrym

def indicator (i j : Nat) : Nat := if i=j then 1 else 0

def full (p n : Nat) (basis : List Line) (coeff : List (List Nat)) : Bool :=
  (List.range n).all fun i =>
    let rs := (coeff[i]?.getD []).zip basis
    (List.range n).all fun j =>
      total (fun L => multiplicity L j) rs % p == indicator i j % p

section
variable {R : Type} [Lean.Grind.CommRing R]
attribute [local instance] Lean.Grind.Semiring.natCast

theorem add_last (x : Nat → R) (f : Nat → Nat) (cols : List Nat) (j : Nat) :
    ev x f (cols++[j]) = ev x f cols + Nat.cast (f j) * x j := by
  induction cols with
  | nil => simp only [List.nil_append, ev]; grind
  | cons i t ih =>
    simp only [List.cons_append, ev, ih]
    grind

theorem single (x : Nat → R) (i n : Nat) :
    ev x (indicator i) (List.range n) = if i < n then x i else 0 := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [List.range_succ, add_last, ih]
    unfold indicator
    split <;> split <;> split <;> grind

def homogeneous (x : Nat → R) (n : Nat) (basis : List Line) : Prop :=
  ∀ L ∈ basis, ev x (multiplicity L) (List.range n) = 0

theorem vanishing (x : Nat → R) (n : Nat) (basis : List Line)
    (h : homogeneous x n basis) (weights : List Nat) :
    ev x (fun i => total (fun L => multiplicity L i) (weights.zip basis)) (List.range n) = 0 := by
  induction weights generalizing basis with
  | nil => simp only [List.zip_nil_left,total,zero_ev]
  | cons k ws ih =>
    cases basis with
    | nil => simp only [List.zip_nil_right,total,zero_ev]
    | cons L ls =>
      have ht := ih ls (fun u hu => h u (List.mem_cons_of_mem _ hu))
      have hl := h L List.mem_cons_self
      rw [List.zip_cons_cons]
      simp only [total]
      rw [coefficients x k (multiplicity L)
        (fun i => total (fun l => multiplicity l i) (ws.zip ls)), hl, ht]
      grind

theorem separates (p n : Nat) (basis : List Line) (coeff : List (List Nat))
    (hp : (Nat.cast p : R)=0) (hc : full p n basis coeff = true)
    (x : Nat → R) (h : homogeneous x n basis) :
    ∀ i < n, x i = 0 := by
  intro i hi
  simp only [full, List.all_eq_true, beq_iff_eq] at hc
  have h1 := hc i (List.mem_range.mpr hi)
  have hs := ev_equal p x _ (indicator i) (List.range n) hp h1
  rw [single, ite_eq_left hi] at hs
  rw [← hs]
  exact vanishing x n basis h _

end
end BranchPrym
