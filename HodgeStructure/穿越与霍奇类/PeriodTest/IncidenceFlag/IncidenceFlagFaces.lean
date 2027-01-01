import IncidenceFlagContract

/-! A fixed monomial degree. The top element represents the deepest permissible face. -/
namespace IncidenceFlag
variable {ι σ K : Type*} [PartialOrder σ] [OrderTop σ] [Field K]
  {V : σ → Type*} [∀ I, AddCommGroup (V I)] [∀ I, Module K (V I)]

structure Faces (ι : Type*) (σ : Type*) [PartialOrder σ] (K : Type*) [Field K]
    (V : σ → Type*) [∀ I, AddCommGroup (V I)] [∀ I, Module K (V I)] where
  sp : ∀ I J : σ, I ≤ J → V J →ₗ[K] V I
  path : ∀ I J L (a : I ≤ J) (b : J ≤ L) (v : V L),
    sp I J a (sp J L b v) = sp I L (le_trans a b) v
  fixed : ∀ I v, sp I I le_rfl v = v
  res : ∀ I, ι → Module.End K (V I)
  joins : ∀ I J (a : I ≤ J) i v, sp I J a (res J i v) = res I i (sp I J a v)
  commute : ∀ I i j, Commute (res I i) (res I j)
  nilp : ∀ I i, IsNilpotent (res I i)

variable (D : Faces ι σ K V) (μ : ι → K)

def shifted (I : σ) (i : ι) : Module.End K (V I) :=
  algebraMap K (Module.End K (V I)) (μ i) + D.res I i

def Fits (x : ∀ I, List ι → V I) : Prop :=
  ∀ I J (a : I ≤ J) l, D.sp I J a (x J l) = x I l

def expand (x : List ι → V ⊤) (I : σ) (l : List ι) : V I :=
  D.sp I ⊤ le_top (x l)

theorem fits_expand (x : List ι → V ⊤) : Fits D (expand D x) :=
  fun I J a l => D.path I J ⊤ a le_top (x l)

theorem via_top {x : ∀ I, List ι → V I} (hx : Fits D x) :
    expand D (x ⊤) = x := funext fun I => funext fun l => hx I ⊤ le_top l

omit [OrderTop σ] in
theorem shift_commute (I : σ) (i j : ι) :
    Commute (shifted D μ I i) (shifted D μ I j) := by
  unfold shifted
  exact Commute.add_left (Algebra.commutes _ _)
    (Commute.add_right (Algebra.commutes _ _).symm (D.commute I i j))

omit [OrderTop σ] in
theorem shift_natural (I J : σ) (a : I ≤ J) (i : ι) (v : V J) :
    D.sp I J a (shifted D μ J i v) = shifted D μ I i (D.sp I J a v) := by
  simp only [shifted, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul, D.joins]

def differential (x : ∀ I, List ι → V I) (I : σ) : List ι → V I :=
  wedgeD (shifted D μ I) (x I)

theorem diff_expand (x : List ι → V ⊤) :
    differential D μ (expand D x) = expand D (wedgeD (shifted D μ ⊤) x) :=
  funext fun I => funext fun l => (natural _ _ (D.sp I ⊤ le_top)
    (shift_natural D μ I ⊤ le_top) x l).symm

def Section (n : ℕ) (x : ∀ I, List ι → V I) : Prop :=
  Fits D x ∧ ∀ I, Form n (x I)

theorem chain {n : ℕ} {x : ∀ I, List ι → V I} (hx : Section D n x) :
    Section D (n+1) (differential D μ x) ∧
    differential D μ (differential D μ x) = 0 := by
  constructor
  · exact ⟨by rw [← via_top D hx.1, diff_expand]; exact fits_expand _ _,
      fun I => diff_form _ (hx.2 I)⟩
  · exact funext fun I => funext fun l => diff_sq _ (shift_commute D μ I) _ l

theorem acyclic_zero (i : ι) (hi : μ i ≠ 0) {x : ∀ I, List ι → V I}
    (hx : Section D 0 x) (hz : differential D μ x = 0) : x = 0 := by
  have ht := zero_word (shifted D μ ⊤) i (scalar_shift_unit (D.nilp ⊤ i) _ hi)
    (x ⊤) (hx.2 ⊤) (fun l => congrFun (congrFun hz ⊤) l)
  exact funext fun I => funext fun l => by
    change x I l = 0
    rw [← hx.1 I ⊤ le_top l, ht l, map_zero]

theorem acyclic_succ (i : ι) (hi : μ i ≠ 0) {n : ℕ} {x : ∀ I, List ι → V I}
    (hx : Section D (n+1) x) (hz : differential D μ x = 0) :
    ∃ y, Section D n y ∧ differential D μ y = x := by
  obtain ⟨y, hy, he⟩ := contract_word _ (shift_commute D μ ⊤) i
    (scalar_shift_unit (D.nilp ⊤ i) _ hi) (x ⊤) (hx.2 ⊤)
    (fun l => congrFun (congrFun hz ⊤) l)
  exact ⟨expand D y, ⟨fits_expand _ _, fun I => map_form hy (D.sp I ⊤ le_top)⟩, by
    rw [diff_expand, he, via_top D hx.1]⟩

end IncidenceFlag
