import IncidenceFlagFaces

/-! At zero multiweight only degree zero survives, with value at the deepest stratum.
At positive multiweight every closed form has the asserted primitive. -/
namespace IncidenceFlag
variable {ι σ K : Type*} [PartialOrder σ] [OrderTop σ] [Field K]
  {V : σ → Type*} [∀ I, AddCommGroup (V I)] [∀ I, Module K (V I)]

variable (D : Faces ι σ K V) (μ : ι → K)

def seed (v : V ⊤) : List ι → V ⊤
  | [] => v
  | _ :: _ => 0

theorem seed_form (v : V ⊤) : Form 0 (seed (ι := ι) v) := by
  constructor
  · intro l hl
    cases l with
    | nil => exact (hl rfl).elim
    | cons => rfl
  · intro u i j w
    cases u <;> simp [seed]

omit [OrderTop σ] in
theorem empty_next [IsEmpty ι] {n : ℕ} {x : ∀ I, List ι → V I}
    (hx : Section D (n+1) x) : x = 0 := by
  funext I l
  cases l with
  | nil => exact (hx.2 I).1 _ (by simp)
  | cons i => exact isEmptyElim i

theorem empty_zero [IsEmpty ι] (x : ∀ I, List ι → V I) :
    Section D 0 x ∧ differential D μ x = 0 ↔ ∃! v, expand D (seed v) = x := by
  constructor
  · rintro ⟨hx, _⟩
    have h : seed (x ⊤ []) = x ⊤ := by
      funext l
      cases l with
      | nil => rfl
      | cons i => exact isEmptyElim i
    refine ⟨x ⊤ [], (congrArg (expand D) h).trans (via_top _ hx.1), ?_⟩
    intro w hw
    have he : D.sp ⊤ ⊤ le_top w = x ⊤ [] := congrFun (congrFun hw ⊤) []
    exact (D.fixed _ w).symm.trans he
  · rintro ⟨v, rfl, _⟩
    have hs : Section D 0 (expand D (seed v)) :=
      ⟨fits_expand _ _, fun I => map_form (seed_form v) (D.sp I ⊤ le_top)⟩
    exact ⟨hs, empty_next D (chain D μ hs).1⟩

theorem nonempty_exact (i : ι) (hi : μ i ≠ 0) (n : ℕ) (x : ∀ I, List ι → V I) :
    Section D (n+1) x ∧ differential D μ x = 0 ↔
       ∃ y, Section D n y ∧ differential D μ y = x := by
  constructor
  · exact fun hx => acyclic_succ D μ i hi hx.1 hx.2
  · rintro ⟨y,hy,rfl⟩
    exact chain D μ hy

theorem initial_kernel (i : ι) (hi : μ i ≠ 0) (x : ∀ I, List ι → V I) :
    Section D 0 x → differential D μ x = 0 → x = 0 :=
  fun h => acyclic_zero D μ i hi h

end IncidenceFlag
