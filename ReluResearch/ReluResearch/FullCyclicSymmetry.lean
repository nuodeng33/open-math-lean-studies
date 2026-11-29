import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
An obstruction to finding 2*MAX7 by tying weights over a three-cycle.
A permutation action of C3 on a finite set decomposes into fixed points
and three-element orbits. An equivariant integer matrix has arbitrary entries
on fixed-to-fixed blocks, constant rows/columns between a fixed point and an
orbit, and circulant 3-by-3 blocks between two orbits. Below all such blocks
are parametrized, with the three phases written explicitly. Biases are zero.
-/
namespace Max7.Cyclic

@[ext] structure State (fixedCount orbitCount : Nat) where
  fixed : Fin fixedCount → ℤ
  a : Fin orbitCount → ℤ
  b : Fin orbitCount → ℤ
  c : Fin orbitCount → ℤ

structure Weights (n t m u : Nat) where
  ff : Fin m → Fin n → ℤ
  fo : Fin m → Fin t → ℤ
  ofx : Fin u → Fin n → ℤ
  w₀ : Fin u → Fin t → ℤ
  w₁ : Fin u → Fin t → ℤ
  w₂ : Fin u → Fin t → ℤ

def output {n t : Nat} (s : State n t) (v : Fin n → ℤ) (w : Fin t → ℤ) : ℤ :=
  (∑ i, v i * s.fixed i) + ∑ j, w j * (s.a j + s.b j + s.c j)

def step {n t m u : Nat} (s : State n t) (W : Weights n t m u) : State m u where
  fixed k := max 0 (output s (W.ff k) (W.fo k))
  a k := max 0 ((∑ i, W.ofx k i * s.fixed i) +
    ∑ j, (W.w₀ k j * s.a j + W.w₁ k j * s.b j + W.w₂ k j * s.c j))
  b k := max 0 ((∑ i, W.ofx k i * s.fixed i) +
    ∑ j, (W.w₀ k j * s.b j + W.w₁ k j * s.c j + W.w₂ k j * s.a j))
  c k := max 0 ((∑ i, W.ofx k i * s.fixed i) +
    ∑ j, (W.w₀ k j * s.c j + W.w₁ k j * s.a j + W.w₂ k j * s.b j))

structure Invariant {n t : Nat} (s : State n t) : Prop where
  fixed_dvd : ∀ i, (3 : ℤ) ∣ s.fixed i
  ab : ∀ j, s.a j = s.b j
  ac : ∀ j, s.a j = s.c j

theorem output_multiple {n t} {s : State n t} (hs : Invariant s)
    (v : Fin n → ℤ) (w : Fin t → ℤ) : (3 : ℤ) ∣ output s v w := by
  apply dvd_add
  · apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (hs.fixed_dvd i) (v i)
  · apply Finset.dvd_sum
    intro j _
    refine ⟨w j * s.a j, ?_⟩
    rw [← hs.ab j, ← hs.ac j]
    ring

theorem step_preserves {n t m u} {s : State n t} (hs : Invariant s) (w : Weights n t m u) :
    Invariant (step s w) := by
  constructor
  · intro k
    change (3 : ℤ) ∣ max 0 (output s (w.ff k) (w.fo k))
    rcases le_total 0 (output s (w.ff k) (w.fo k)) with h | h
    · simpa only [max_eq_right h] using output_multiple hs (w.ff k) (w.fo k)
    · simp [max_eq_left h]
  · intro k; simp only [step, ← hs.ab, ← hs.ac]
  · intro k; simp only [step, ← hs.ab, ← hs.ac]

/-- Seven inputs: the four fixed coordinates are zero, the cyclic triple is one. -/
def probe : State 4 1 := ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1⟩

private theorem probe_ok : Invariant probe := ⟨fun _ => dvd_zero _, fun _ => rfl, fun _ => rfl⟩

/-- Actual states reachable at the probe with arbitrary finite depth and widths. -/
inductive Reachable : {n t : Nat} → State n t → Prop where
  | input : Reachable probe
  | layer {n t m u : Nat} {s : State n t} :
    Reachable s → (w : Weights n t m u) → Reachable (step s w)

theorem reachable_invariant {n t} {s : State n t} (hs : Reachable s) : Invariant s := by
  induction hs with
  | input => exact probe_ok
  | layer _ w ih => exact step_preserves ih w

/-- The probe has maximum one. No such invariant scalar output is twice that value.
This holds even if only a single C3 input symmetry is imposed on the architecture. -/
theorem no_two_at_probe {n t} {s : State n t} (hs : Reachable s)
    (v : Fin n → ℤ) (w : Fin t → ℤ) : output s v w ≠ 2 := by
  intro bad
  have impossible := output_multiple (reachable_invariant hs) v w
  rw [bad] at impossible
  norm_num at impossible

def rotate {n t} (s : State n t) : State n t := ⟨s.fixed, s.b, s.c, s.a⟩

private theorem output_rotate {n t} (s : State n t) (v : Fin n → ℤ) (w : Fin t → ℤ) :
    output (rotate s) v w = output s v w := by
  simp only [output, rotate, add_comm, add_assoc]

private theorem step_rotate {n t m u} (s : State n t) (w : Weights n t m u) :
    step (rotate s) w = rotate (step s w) := by
  apply State.ext
  · funext i; exact congrArg (max 0) (output_rotate s (w.ff i) (w.fo i))
  all_goals rfl

abbrev Bits := Fin 64
def rot (z : Bits) : Bits :=
  ⟨(z.val/2)%4 + 4*(z.val%2) + 8*((z.val/16)%4) + 32*((z.val/8)%2), by omega⟩
def flip (k : Fin 6) (z : Bits) : Bits :=
  ⟨(z.val ^^^ 2^k.val) % 64, Nat.mod_lt _ (by decide)⟩
def sample (z : Bits) : State 1 2 where
  fixed _ := 0
  a i := if z.val.testBit (3*i.val) then 1 else 0
  b i := if z.val.testBit (3*i.val+1) then 1 else 0
  c i := if z.val.testBit (3*i.val+2) then 1 else 0

private theorem rotate_sample (z : Bits) : sample (rot z) = rotate (sample z) := by
  have a : ∀ (z : Bits) (i : Fin 2), (sample (rot z)).a i = (sample z).b i := by decide
  have b : ∀ (z : Bits) (i : Fin 2), (sample (rot z)).b i = (sample z).c i := by decide
  have c : ∀ (z : Bits) (i : Fin 2), (sample (rot z)).c i = (sample z).a i := by decide
  exact State.ext rfl (funext (a z)) (funext (b z)) (funext (c z))

inductive Circuit : {n t : Nat} → (Bits → State n t) → Prop where
  | inputs : Circuit sample
  | layer {n t m u : Nat} {f : Bits → State n t} : Circuit f →
    (w : Weights n t m u) → Circuit (fun z => step (f z) w)

private theorem circuit_equivariant {n t} {f : Bits → State n t} (h : Circuit f) :
    ∀ z, f (rot z) = rotate (f z) := by
  induction h with
  | inputs => exact rotate_sample
  | layer _ w ih => intro z; simp only [ih, step_rotate]

private theorem circuit_fixed {n t} {f : Bits → State n t} (h : Circuit f)
    {z : Bits} (hz : rot z = z) : Invariant (f z) := by
  induction h with
  | inputs =>
    have e := rotate_sample z
    rw [hz] at e
    exact ⟨fun _ => dvd_zero _, fun j => congrArg (fun s => s.a j) e,
      fun j => (congrArg (fun s => s.c j) e).symm⟩
  | layer _ w ih => exact step_preserves ih w

private def even (z : Bits) : Bool :=
  (((List.range 6).filter (fun i => z.val.testBit i)).length % 2 == 0)
private def verts (e : Bool) : List Bits := (List.finRange 64).filter (fun z => even z == e)
private def fixed (e : Bool) := (verts e).filter (fun z => rot z == z)
private def reps (e : Bool) := (verts e).filter (fun z => decide (z < rot z ∧ z < rot (rot z)))
private def triple (z : Bits) := [z, rot z, rot (rot z)]
private theorem split_orbits : ∀ e : Bool,
    (verts e).Perm (fixed e ++ (reps e).flatMap triple) := by decide
private theorem flip_perms : ∀ k : Fin 6, ((verts true).map (flip k)).Perm (verts false) := by decide

def detector (f : Bits → ℤ) : ℤ := ((verts true).map f).sum - ((verts false).map f).sum

private theorem sum_perm {xs ys : List Bits} (h : xs.Perm ys) (f : Bits → ℤ) :
    (xs.map f).sum = (ys.map f).sum := (h.map f).sum_eq

theorem axis_zero (f : Bits → ℤ) (k : Fin 6) (h : ∀ z, f (flip k z) = f z) :
    detector f = 0 := by
  have eq := sum_perm (flip_perms k) f
  simp only [List.map_map, Function.comp_def, h] at eq
  exact sub_eq_zero.mpr eq

private theorem orbit_dvd (f : Bits → ℤ) (hr : ∀ z, f (rot z) = f z)
    (hf : ∀ z, rot z = z → (3 : ℤ) ∣ f z) (e : Bool) :
    (3 : ℤ) ∣ ((verts e).map f).sum := by
  rw [sum_perm (split_orbits e) f, List.map_append, List.sum_append]
  apply dvd_add
  · have aux (xs : List Bits) (h : ∀ z ∈ xs, rot z = z) : (3 : ℤ) ∣ (xs.map f).sum := by
      induction xs with
      | nil => simp
      | cons z zs ih =>
        exact dvd_add (hf z (h z (by simp))) (ih (fun j hj => h j (by simp [hj])))
    exact aux _ (fun z hz => by simpa [fixed] using (List.mem_filter.mp hz).2)
  · have aux (xs : List Bits) : (3 : ℤ) ∣ ((xs.flatMap triple).map f).sum := by
      induction xs with
      | nil => simp
      | cons z zs ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append]
        apply dvd_add _ ih
        refine ⟨f z, ?_⟩
        simp [triple, hr]
        ring
    exact aux _

theorem detector_divisible {n t} {f : Bits → State n t} (h : Circuit f)
    (v : Fin n → ℤ) (w : Fin t → ℤ) :
    (3 : ℤ) ∣ detector (fun z => output (f z) v w) := by
  apply dvd_sub
  all_goals
    apply orbit_dvd
    · intro z; rw [circuit_equivariant h, output_rotate]
    · exact fun z hz => output_multiple (circuit_fixed h hz) v w

private theorem sum_pair (xs : List Bits) (f g : Bits → ℤ) :
    (xs.map (fun z => f z + g z)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih => simp [ih]; ring

private theorem det_add (f g : Bits → ℤ) :
    detector (fun z => f z + g z) = detector f + detector g := by
  simp only [detector, sum_pair]; ring

def twiceMax (z : Bits) : ℤ := if z = 0 then 0 else 2
private theorem twice_value : detector twiceMax = -2 := by decide

/-- An unrestricted integer-valued correction that ignores any one of the six
axes has zero alternating interaction. The property is preserved under sums. -/
inductive Corrections : (Bits → ℤ) → Prop where
  | axis (f : Bits → ℤ) (k : Fin 6) : (∀ z, f (flip k z) = f z) → Corrections f
  | add {f g} : Corrections f → Corrections g → Corrections (fun z => f z + g z)

theorem corrected_obstruction {n t} {f : Bits → State n t} (h : Circuit f)
    (v : Fin n → ℤ) (w : Fin t → ℤ) {g} (hg : Corrections g) :
    (fun z => output (f z) v w + g z) ≠ twiceMax := by
  have zg : detector g = 0 := by
    induction hg with
    | axis f k h => exact axis_zero f k h
    | add _ _ ih₁ ih₂ => rw [det_add, ih₁, ih₂]; norm_num
  intro eq
  have bad := congrArg detector eq
  rw [det_add, zg, add_zero, twice_value] at bad
  have dv := detector_divisible h v w
  rw [bad] at dv
  norm_num at dv

#print axioms no_two_at_probe
#print axioms corrected_obstruction
end Max7.Cyclic
