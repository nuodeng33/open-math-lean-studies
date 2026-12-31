import JetBandGaps

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

structure Layers (A : Type*) [AddCommGroup A] where
  val : ℕ → ℕ → AddSubgroup A
  anti : ∀ i a b, a ≤ b → val i b ≤ val i a

def band (F : Layers A) (a : ℕ → ℕ) : AddSubgroup (ℕ → A) where
  carrier := {x | ∀ i, x i ∈ F.val i (a i)}
  zero_mem' := fun i => (F.val i (a i)).zero_mem
  add_mem' := fun hx hy i => (F.val i (a i)).add_mem (hx i) (hy i)
  neg_mem' := fun hx i => (F.val i (a i)).neg_mem (hx i)

theorem band_le (F : Layers A) {a b : ℕ → ℕ} (le : ∀ i, a i ≤ b i) :
    band F b ≤ band F a :=
  fun _ h i => F.anti i _ _ (le i) (h i)

theorem band_inter (F : Layers A) {a b : ℕ → ℕ} (x : ℕ → A) :
    x ∈ band F (fun i => max (a i) (b i)) ↔ x ∈ band F a ∧ x ∈ band F b := by
  constructor
  · exact fun h => ⟨band_le F (fun _ => le_max_left _ _) h,
      band_le F (fun _ => le_max_right _ _) h⟩
  · rintro ⟨ha,hb⟩ i
    change x i ∈ F.val i (max (a i) (b i))
    rcases le_total (a i) (b i) with he | he
    · rw [max_eq_right he]
      exact hb i
    rw [max_eq_left he]
    exact ha i

structure Step (F : Layers A) (G : Layers B) where
  v : ℕ → (A →+ B)
  h : ℕ → (A →+ B)
  down : ∀ i a x, x ∈ F.val i a → v i x ∈ G.val i a
  across : ∀ i a x, x ∈ F.val i a → h i x ∈ G.val (i+1) (a-1)

variable {F : Layers A} {G : Layers B} {H : Layers C}

def diff (D : Step F G) : (ℕ → A) →+ (ℕ → B) where
  toFun x
    | 0 => D.v 0 (x 0)
    | i+1 => D.v (i+1) (x (i+1)) + D.h i (x i)
  map_zero' := by funext i; cases i <;> simp
  map_add' := by intro x y; funext i; cases i <;> simp [add_add_add_comm]

theorem diff_zero (D : Step F G) (x : ℕ → A) :
    diff D x 0 = D.v 0 (x 0) := rfl

theorem diff_succ (D : Step F G) (x : ℕ → A) (i : ℕ) :
    diff D x (i+1) = D.v (i+1) (x (i+1)) + D.h i (x i) := rfl

theorem diff_mem (D : Step F G) {a : ℕ → ℕ} (ha : Descends a)
    {x : ℕ → A} (hx : x ∈ band F a) : diff D x ∈ band G a := by
  intro i
  cases i with
  | zero => exact D.down 0 _ _ (hx 0)
  | succ j =>
    rw [diff_succ]
    exact (G.val _ _).add_mem (D.down _ _ _ (hx _))
      (G.anti _ _ _ (ha j) (D.across _ _ _ (hx j)))

def unitCol (i : ℕ) (x : A) : ℕ → A := fun j => if j = i then x else 0

theorem unit_mem {a : ℕ → ℕ} {i : ℕ} {x : A} (hx : x ∈ F.val i (a i)) :
    unitCol i x ∈ band F a := by
  intro j
  unfold unitCol
  split
  · subst j
    exact hx
  · exact (F.val _ _).zero_mem

theorem diff_at (D : Step F G) (i : ℕ) (x : A) :
    diff D (unitCol i x) i = D.v i x := by
  cases i with
  | zero => simp [diff_zero,unitCol]
  | succ j => simp [diff_succ,unitCol]

theorem diff_before (D : Step F G) {i j : ℕ} (h : j < i) (x : A) :
    diff D (unitCol i x) j = 0 := by
  cases j with
  | zero => simp [diff_zero,unitCol,h.ne]
  | succ j =>
    have he : j ≠ i := by omega
    simp [diff_succ,unitCol,h.ne,he]

end JetBand
