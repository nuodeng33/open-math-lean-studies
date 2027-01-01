import IncidenceFlagWord

/-! Differential and left contraction in homogeneous alternating degree. -/
namespace IncidenceFlag
variable {ι K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Form (n : ℕ) (x : List ι → V) : Prop :=
  (∀ l : List ι, l.length ≠ n → x l = 0) ∧
  ∀ (u : List ι) (i j : ι) (v : List ι), x (u ++ i :: j :: v) = -x (u ++ j :: i :: v)

theorem map_form {n : ℕ} {x : List ι → V} (hx : Form n x) (f : V →ₗ[K] W) :
    Form n (fun w => f (x w)) :=
  ⟨fun l hl => (congrArg f (hx.1 l hl)).trans (map_zero f),
   fun u i j v => (congrArg f (hx.2 u i j v)).trans (map_neg f _)⟩

theorem insert_form {n : ℕ} {x : List ι → V} (hx : Form (n+1) x) (i : ι) :
    Form n (fun l => x (i :: l)) :=
  ⟨fun l hl => hx.1 _ (by simpa using hl),fun u j k v => hx.2 (i :: u) j k v⟩

theorem diff_neg (A : ι → Module.End K V) (x : List ι → V) (l : List ι) :
    wedgeD A (fun w => -x w) l = -wedgeD A x l := by
  induction l generalizing x with
  | nil => simp [wedgeD]
  | cons i l ih =>
    rw [wedgeD, wedgeD, map_neg, ih (fun w => x (i :: w))]
    abel

theorem diff_form (A : ι → Module.End K V) {n : ℕ} {x : List ι → V}
    (hx : Form n x) : Form (n+1) (wedgeD A x) := by
  constructor
  · intro l
    suffices aux : ∀ (z : List ι → V), (∀ t : List ι, t.length + 1 = l.length → z t = 0) →
        wedgeD A z l = 0 from fun hl => aux x (fun t ht => hx.1 t (by omega))
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      intro z hz
      rw [wedgeD, hz l rfl, map_zero, ih (fun t => z (i :: t))
          (fun t ht => hz _ (by simpa using ht)), sub_self]
  · intro u i j v
    suffices aux : ∀ (z : List ι → V),
        (∀ (l : List ι) (i j : ι) (w : List ι),
            z (l ++ i :: j :: w) = -z (l ++ j :: i :: w)) →
        wedgeD A z (u ++ i :: j :: v) = -wedgeD A z (u ++ j :: i :: v) from aux x hx.2
    induction u with
    | nil =>
      intro z hz
      simp only [List.nil_append, wedgeD]
      have h : (fun w => z (i :: j :: w)) = fun w => -z (j :: i :: w) :=
        funext (fun w => hz [] i j w)
      rw [h, diff_neg]
      abel
    | cons a u ih =>
      intro z hz
      simp only [List.cons_append, wedgeD]
      rw [hz, map_neg, ih (fun t => z (a :: t)) (fun l i j w => hz (a :: l) i j w)]
      abel

end IncidenceFlag
