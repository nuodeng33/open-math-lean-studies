import DiPath

/-! Equal total in the doubled group is exactly the obstruction
for signed positions with the same absolute weights. -/
namespace DiFiber
open Finset DiFlow DiHalf DiQuot DiPath
variable {d : ℕ} {I : Type*} [DecidableEq I]
    {A B E S : Finset I} {w v : I → ZMod (2*d)}

theorem flipTotal (w : I → ZMod (2*d)) (sub : A ⊆ S) :
    (∑ i ∈ S, DiPath.flip A w i) = (∑ i ∈ S, w i) - ((∑ i ∈ A, w i) + (∑ i ∈ A, w i)) := by
  have h1 : ∀ i ∈ S \ A, DiPath.flip A w i = w i := by
    intro i hi
    simp [DiPath.flip,(mem_sdiff.mp hi).2]
  have h2 : ∀ i ∈ A, DiPath.flip A w i = -w i := by
    intro i hi
    simp [DiPath.flip,hi]
  rw [← sum_sdiff (f:=DiPath.flip A w) sub,← sum_sdiff (f:=w) sub,
    sum_congr rfl h1,sum_congr rfl h2,sum_neg_distrib]
  abel

theorem preserves (h : Path S w v) :
    (∑ i ∈ S, w i) = (∑ i ∈ S, v i) := by
  induction h with
  | refl => rfl
  | small w A sub _ hs =>
    rw [flipTotal w sub,hs,halfTwice,sub_zero]
  | pair w A sub _ hs =>
    rw [flipTotal w sub,hs,zero_add,sub_zero]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem stable (h : Path S w v) (hu : ∀ i ∈ E, IsUnit (w i)) :
    ∀ i ∈ E, IsUnit (v i) := by
  induction h with
  | refl => exact hu
  | small w A => exact flipUnit hu A
  | pair w A => exact flipUnit hu A
  | trans _ _ ih ih' => exact ih' (ih hu)

theorem locality (h : Path S w v) {i : I} (hi : i ∉ S) : v i = w i := by
  induction h with
  | refl => rfl
  | small w A sub => simp [DiPath.flip,show i ∉ A from fun m => hi (sub m)]
  | pair w A sub => simp [DiPath.flip,show i ∉ A from fun m => hi (sub m)]
  | trans _ _ ih ih' => exact ih'.trans ih

theorem signs (h : Path S w v) (i : I) : v i = w i ∨ v i = -w i := by
  induction h with
  | refl => exact Or.inl rfl
  | small w A => by_cases h : i ∈ A <;> simp [DiPath.flip,h]
  | pair w A => by_cases h : i ∈ A <;> simp [DiPath.flip,h]
  | trans _ _ ih ih' =>
    rcases ih with hp|hp <;> rcases ih' with hq|hq <;> simp [hp,hq]

variable [NeZero (2*d)]

theorem same (hd : Odd d) (len : 2*d ≤ S.card+3)
    (hu : ∀ i ∈ S, IsUnit (w i)) (sub : A ⊆ S) :
    Path S w (DiPath.flip A w) ↔ π d (∑ i ∈ A, w i) = 0 := by
  refine ⟨?_,reach hd len hu sub⟩
  intro h
  have e := preserves h
  rw [flipTotal w sub] at e
  exact (vanish _).mpr (dichotomy _ (by
    have hk := congrArg (fun x => (∑ i ∈ S, w i) - x) e
    simpa using hk.symm))

theorem fiber (hd : Odd d) (len : 2*d ≤ S.card+3)
    (hu : ∀ i ∈ S, IsUnit (w i)) :
    Path S w v ↔ ((∑ i ∈ S, w i) = (∑ i ∈ S, v i) ∧
      (∀ i ∉ S, v i = w i) ∧ ∀ i, v i = w i ∨ v i = -w i) := by
  refine ⟨fun h => ⟨preserves h,fun _ hi => locality h hi,signs h⟩,?_⟩
  rintro ⟨h1,h2,h3⟩
  let A := S.filter fun i => v i ≠ w i
  have sub : A ⊆ S := filter_subset _ _
  have e : v = DiPath.flip A w := by
    funext i
    by_cases hi : i ∈ S
    · by_cases eq : v i = w i
      · have hA : i ∉ A := fun h => (mem_filter.mp h).2 eq
        simpa only [DiPath.flip,ite_eq_right hA] using eq
      · have hn := (h3 i).resolve_left eq
        have hA : i ∈ A := mem_filter.mpr ⟨hi,eq⟩
        simpa only [DiPath.flip,ite_eq_left hA] using hn
    · simp [DiPath.flip,A,hi,h2 i hi]
  rw [e]
  rw [e,flipTotal w sub] at h1
  apply reach hd len hu sub
  apply (vanish _).mpr
  apply dichotomy
  have hk := congrArg (fun x => (∑ i ∈ S, w i) - x) h1
  simpa using hk.symm

theorem charge (hd : Odd d) (len : 2*d ≤ S.card+3)
    (hu : ∀ i ∈ S, IsUnit (w i)) (asub : A ⊆ S) (bsub : B ⊆ S) :
    Path S (DiPath.flip A w) (DiPath.flip B w) ↔ π d (∑ i ∈ A, w i) = π d (∑ i ∈ B, w i) := by
  rw [fiber hd len (flipUnit hu A),flipTotal w asub,flipTotal w bsub]
  have ends : ∀ i ∉ S, DiPath.flip B w i = DiPath.flip A w i := by
    intro i hi
    simp [DiPath.flip,show i ∉ A from fun h => hi (asub h),show i ∉ B from fun h => hi (bsub h)]
  have sg : ∀ i, DiPath.flip B w i = DiPath.flip A w i ∨ DiPath.flip B w i = -DiPath.flip A w i := by
    intro i
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [DiPath.flip,ha,hb]
  rw [and_iff_left (And.intro ends sg),sub_right_inj,← sub_eq_zero (a:=π d _),← map_sub,
    vanish]
  constructor
  · intro eq
    apply dichotomy
    rw [sub_add_sub_comm,eq,sub_self]
  · intro h
    have hh : ((∑ i ∈ A, w i)-(∑ i ∈ B, w i)) +
        ((∑ i ∈ A, w i)-(∑ i ∈ B, w i)) = 0 := by
      rcases h with hz|hz
      · rw [hz,zero_add]
      · rw [hz,halfTwice]
    rw [sub_add_sub_comm] at hh
    exact sub_eq_zero.mp hh

end DiFiber
