import SweepPathSheets

namespace SweepPath
open Set
variable {J D Y : Type*} [TopologicalSpace D] [MetricSpace Y]
    (a : J → unitInterval → Y) (z : unitInterval → Y) (f : D → unitInterval × Y)

def Feasible (k : ℕ) (r : ℝ) :=
  ∃ j : Fin k → J, ∀ t, ∃ i, dist (z t) (a (j i) t) ≤ r

def Offered (k : ℕ) (r : ℝ) :=
  ∃ U : Fin k → Set D, (∀ i, IsPathConnected (U i)) ∧
    ∀ t, ∃ i, ∃ y, (t,y) ∈ f '' U i ∧ dist (z t) y ≤ r

theorem lower [Countable J] (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t)
    (hf : Continuous f) (sub : range f ⊆ actual a) {k : ℕ} {r : ℝ}
    (h : Offered z f k r) : Feasible a z k r := by
  obtain ⟨U,hu,h⟩ := h
  choose j hj using fun i => path_image a ha sep f hf (hu i)
    (fun x _ => sub (mem_range_self x))
  refine ⟨j,fun t => ?_⟩
  obtain ⟨i,y,hy,hd⟩ := h t
  obtain ⟨s,he⟩ := hj i hy
  have heq : a (j i) t = y := by
    have het : s = t := congrArg Prod.fst he
    subst s
    exact congrArg Prod.snd he
  exact ⟨i,heq.symm ▸ hd⟩

def recorded (a : J → unitInterval → Y) : actual a → unitInterval × Y := Subtype.val

omit [MetricSpace Y] in
theorem full : range (recorded a) = actual a := Subtype.range_coe

theorem lifted_sheet (ha : ∀ j, Continuous (a j)) (j : J) :
    ∃ U : Set (actual a), IsPathConnected U ∧ recorded a '' U = sheet a j := by
  let U := recorded a ⁻¹' sheet a j
  have he : recorded a '' U = sheet a j := by
    unfold U
    rw [image_preimage_eq_of_subset]
    rw [full]
    exact within a j
  refine ⟨U,Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr ?_,he⟩
  change IsPathConnected (recorded a '' U)
  rw [he]
  exact path_sheet a ha j

theorem equality [Countable J] (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) (k : ℕ) (r : ℝ) :
    Offered z (recorded a) k r ↔ Feasible a z k r := by
  refine ⟨lower a z (recorded a) ha sep continuous_subtypeVal (full a).subset,?_⟩
  rintro ⟨j,hj⟩
  choose U hu hm using fun i => lifted_sheet a ha (j i)
  refine ⟨U,hu,fun t => ?_⟩
  obtain ⟨i,hi⟩ := hj t
  exact ⟨i,a (j i) t,by rw [hm]; exact ⟨t,rfl⟩,hi⟩

end SweepPath
