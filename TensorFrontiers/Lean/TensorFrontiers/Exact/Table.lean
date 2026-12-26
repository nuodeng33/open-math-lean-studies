module

public import TensorFrontiers.Exact.Projection
public import TensorFrontiers.Exact.Samples

/-! Eliminate a coordinate from a finite sign test and evaluate the
result using a finite root table. The integer guard computation and
the real lifting computation are distinct. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.RealProjection Polynomial Set Filter Topology
open scoped Polynomial Classical

namespace TensorFrontiers.Exact

abbrev ZPoly (ι : Type*) := MvPolynomial ι ℤ

variable {ι : Type*}

def atPoint (x : ι → ℝ) : ZPoly ι →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x

@[simp] theorem atPoint_X (x : ι → ℝ) (i : ι) :
    atPoint x (MvPolynomial.X i) = x i := MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem atPoint_C (x : ι → ℝ) (k : ℤ) :
    atPoint x (MvPolynomial.C k) = k := MvPolynomial.eval₂Hom_C _ _ _

/-- Split off a variable, keeping the other labels unchanged. -/
def isolate (i : ι) : ZPoly ι →+* (ZPoly ι)[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (fun j => if j = i then X else Polynomial.C (MvPolynomial.X j))

def lineAt (i : ι) (x : ι → ℝ) (p : ZPoly ι) := (isolate i p).map (atPoint x)

theorem lineAt_eval (i : ι) (x : ι → ℝ) (p : ZPoly ι) (t : ℝ) :
    (lineAt i x p).eval t = atPoint (Function.update x i t) p := by
  have h : (Polynomial.eval₂RingHom (atPoint x) t).comp (isolate i) =
      atPoint (Function.update x i t) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [isolate]
    · intro j
      by_cases hj : j = i
      · subst j
        simp [isolate]
      simp [isolate, hj, Function.update_of_ne]
  rw [lineAt, eval_map]
  exact DFunLike.congr_fun h p

structure Test (ι : Type*) where
  guards : Finset (ZPoly ι)
  accepts : (ι → ℝ) → Prop

namespace Test

def Sound (A : Test ι) : Prop :=
  ∀ x y, Agrees A.guards (atPoint x) (atPoint y) → (A.accepts x ↔ A.accepts y)

def neg (A : Test ι) : Test ι := ⟨A.guards, fun x => ¬ A.accepts x⟩

theorem Sound.neg {A : Test ι} (h : A.Sound) : A.neg.Sound :=
  fun x y he => not_congr (h x y he)

def points (A : Test ι) (i : ι) (x : ι → ℝ) : Finset ℝ :=
  testPoints (zeros (A.guards.image (lineAt i x)))

def ex (i : ι) (A : Test ι) : Test ι :=
  ⟨projectOut (A.guards.image (isolate i)),
    fun x => ∃ t ∈ A.points i x, A.accepts (Function.update x i t)⟩

def all (i : ι) (A : Test ι) : Test ι := (ex i A.neg).neg

variable {A : Test ι}

theorem ex_iff (ha : A.Sound) (i : ι) (x : ι → ℝ) :
    (ex i A).accepts x ↔ ∃ t, A.accepts (Function.update x i t) := by
  constructor
  · rintro ⟨t, _, h⟩
    exact ⟨t, h⟩
  rintro ⟨a, h⟩
  obtain ⟨b, hb, hsign⟩ := sample (A.guards.image (lineAt i x)) a
  refine ⟨b, hb, (ha _ _ ?_).mp h⟩
  intro p hp
  rw [← lineAt_eval, ← lineAt_eval]
  exact hsign _ (Finset.mem_image_of_mem _ hp)

theorem Sound.ex {A : Test ι} (ha : A.Sound) (i : ι) : (Test.ex i A).Sound := by
  have send (x y : ι → ℝ) (he : Agrees (Test.ex i A).guards (atPoint x) (atPoint y)) :
      (Test.ex i A).accepts x → (Test.ex i A).accepts y := by
    rw [ex_iff ha, ex_iff ha]
    rintro ⟨a, h⟩
    obtain ⟨b, hb⟩ := projectOut_spec (A.guards.image (isolate i)) _ _ he a
    refine ⟨b, (ha _ _ ?_).mp h⟩
    intro p hp
    rw [← lineAt_eval, ← lineAt_eval]
    exact hb _ (Finset.mem_image_of_mem _ hp)
  exact fun x y h => ⟨send x y h, send y x (fun p hp => (h p hp).symm)⟩

theorem Sound.all (ha : A.Sound) (i : ι) : (Test.all i A).Sound :=
  (ha.neg.ex i).neg

theorem all_iff (ha : A.Sound) (i : ι) (x : ι → ℝ) :
    (all i A).accepts x ↔ ∀ t, A.accepts (Function.update x i t) := by
  change (¬ (ex i A.neg).accepts x) ↔ _
  rw [ex_iff ha.neg]
  simp [neg]

def someBlock (L : List ι) (A : Test ι) : Test ι := L.foldr ex A

def everyBlock (L : List ι) (A : Test ι) : Test ι := (someBlock L A.neg).neg

theorem Sound.someBlock (ha : A.Sound) (L : List ι) : (Test.someBlock L A).Sound := by
  induction L with
  | nil => exact ha
  | cons i L ih => exact ih.ex i

theorem Sound.everyBlock (ha : A.Sound) (L : List ι) : (Test.everyBlock L A).Sound :=
  (ha.neg.someBlock L).neg

def Fixed (L : List ι) (x y : ι → ℝ) := ∀ i, i ∉ L → y i = x i

theorem someBlock_iff (ha : A.Sound) (L : List ι) (x : ι → ℝ) :
    (someBlock L A).accepts x ↔ ∃ y, Fixed L x y ∧ A.accepts y := by
  induction L generalizing x with
  | nil =>
    exact ⟨fun h => ⟨x, fun _ _ => rfl, h⟩, by
      rintro ⟨y, hy, ht⟩
      have he : y = x := funext fun i => hy i (by simp)
      rwa [he] at ht⟩
  | cons i L ih =>
    change (ex i (someBlock L A)).accepts x ↔ _
    rw [ex_iff (ha.someBlock L)]
    simp_rw [ih]
    constructor
    · rintro ⟨t, y, hy, ht⟩
      refine ⟨y, ?_, ht⟩
      intro j hj
      have h : j ≠ i ∧ j ∉ L := by simpa using hj
      rw [hy j h.2, Function.update_of_ne h.1]
    · rintro ⟨y, hy, ht⟩
      refine ⟨y i, y, ?_, ht⟩
      intro j hj
      by_cases h : j = i
      · subst j; simp
      rw [Function.update_of_ne h]
      exact hy j (by simp [hj, h])

theorem everyBlock_iff (ha : A.Sound) (L : List ι) (x : ι → ℝ) :
    (everyBlock L A).accepts x ↔ ∀ y, Fixed L x y → A.accepts y := by
  change (¬ (someBlock L A.neg).accepts x) ↔ _
  rw [someBlock_iff ha.neg]
  simp [neg]

end Test
end TensorFrontiers.Exact
