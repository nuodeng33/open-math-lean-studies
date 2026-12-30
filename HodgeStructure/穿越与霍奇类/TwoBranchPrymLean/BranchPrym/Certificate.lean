/-! A finite dual certificate for the line equations. -/
namespace BranchPrym

structure Line where
  a : Nat
  b : Nat
  e : Nat
  k : Nat
  i : Nat
  j : Nat
  l : Nat
  m : Nat

abbrev Row := Nat × Line

def multiplicity (L : Line) (i : Nat) : Nat :=
  (if L.i = i then 1 else 0) + (if L.j = i then 1 else 0) +
  (if L.l = i then 1 else 0) + (if L.m = i then 1 else 0)

def total (f : Line → Nat) : List Row → Nat
  | [] => 0
  | (k,L) :: rows => k*f L + total f rows

def cert (p : Nat) (goal : Nat → Nat) (cols : List Nat) (rows : List Row)
    (res : Nat) : Bool :=
  (total (fun _ => 1) rows)%p == 0 &&
  (total (fun L => L.e) rows)%p == res%p &&
  cols.all (fun i => (total (fun L => multiplicity L i) rows)%p == (goal i)%p)

section
variable {R : Type} [Lean.Grind.CommRing R]

attribute [local instance] Lean.Grind.Semiring.natCast

def ev (x : Nat → R) (f : Nat → Nat) : List Nat → R
  | [] => 0
  | i :: t => Nat.cast (f i)*x i + ev x f t

theorem coefficients (x : Nat → R) (k : Nat) (f g : Nat → Nat) (cols : List Nat) :
    ev x (fun i => k*f i+g i) cols =
      Nat.cast k * ev x f cols + ev x g cols := by
  induction cols with
  | nil => simp only [ev]; grind
  | cons a t ih =>
    simp only [ev, ih]
    grind

theorem zero_ev (x : Nat → R) (cols : List Nat) :
    ev x (fun _ => 0) cols = 0 := by
  induction cols with
  | nil => rfl
  | cons i t ih =>
    simp only [ev, ih]
    grind

def fits (x : Nat → R) (c : R) (cols : List Nat) (rows : List Row) : Prop :=
  ∀ u ∈ rows, ev x (multiplicity u.2) cols = c + Nat.cast u.2.e

theorem combined (x : Nat → R) (c : R) (cols : List Nat) (rows : List Row)
    (h : fits x c cols rows) :
    ev x (fun i => total (fun L => multiplicity L i) rows) cols =
      Nat.cast (total (fun _ => 1) rows) * c + Nat.cast (total Line.e rows) := by
  induction rows with
  | nil =>
    simp only [total, zero_ev]
    grind
  | cons u rows ih =>
    obtain ⟨k,L⟩ := u
    have hu : ev x (multiplicity L) cols = c + Nat.cast L.e :=
      h (k,L) (List.mem_cons_self)
    have hr := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [total]
    rw [coefficients x k (multiplicity L) (fun i => total (fun l => multiplicity l i) rows), hr, hu]
    grind

theorem cast_equal (p a b : Nat) (hp : (Nat.cast p : R)=0) (h : a%p=b%p) :
    (Nat.cast a : R) = Nat.cast b := by
  have h₁ := congrArg (fun i : Nat => (Nat.cast i : R)) (Nat.mod_add_div a p)
  have h₂ := congrArg (fun i : Nat => (Nat.cast i : R)) (Nat.mod_add_div b p)
  grind

theorem ev_equal (p : Nat) (x : Nat → R) (f g : Nat → Nat) (cols : List Nat)
    (hp : (Nat.cast p : R)=0)
    (h : ∀ i ∈ cols, f i % p = g i % p) :
    ev x f cols = ev x g cols := by
  induction cols with
  | nil => rfl
  | cons i t ih =>
    have hi := cast_equal p (f i) (g i) hp (h i List.mem_cons_self)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [ev, hi, ht]

theorem certificate (p : Nat) (goal : Nat → Nat) (cols : List Nat) (rows : List Row)
    (res : Nat) (x : Nat → R) (c : R)
    (hp : (Nat.cast p : R) = 0) (key : cert p goal cols rows res = true)
    (h : fits x c cols rows) :
    ev x goal cols = Nat.cast res := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at key
  have h₁ := cast_equal p (total (fun _ => 1) rows) 0 hp key.1.1
  have h₂ := cast_equal p (total Line.e rows) res hp key.1.2
  have h₃ := ev_equal p x (fun i => total (fun L => multiplicity L i) rows) goal cols hp key.2
  rw [← h₃, combined x c cols rows h, h₁, h₂]
  grind

theorem obstruction (p : Nat) (cols : List Nat) (rows : List Row)
    (x : Nat → R) (c : R) (hp : (Nat.cast p : R) = 0) (hone : (1:R) ≠ 0)
    (key : cert p (fun _ => 0) cols rows 1 = true) :
    ¬ fits x c cols rows := by
  intro h
  have ht := certificate p (fun _ => 0) cols rows 1 x c hp key h
  rw [zero_ev] at ht
  grind

end
end BranchPrym
