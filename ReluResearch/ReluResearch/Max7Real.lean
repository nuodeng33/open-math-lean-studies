import ReluResearch.Max7Bounded
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Real-input interpretations of the two integer-weight architectures. -/
namespace Max7.RealModel

abbrev Row := Index → ℝ
abbrev Map7 := Row → ℝ
def realMax (x : Row) : ℝ := indices.foldl (fun z i => max z (x i)) (x 0)

private def along (x : Input) (t : ℝ) : Row := fun i => t * (x i : ℝ)
private def Agrees (f : Map7) (g : Feature) : Prop :=
  ∀ (x : Input) (t : ℝ), 0 ≤ t → f (along x t) = t * (g x : ℝ)

private theorem posScale {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    max 0 (t * v) = t * max 0 v := by
  simpa only [mul_zero] using (mul_max_of_nonneg (a := t) 0 v ht).symm

private theorem agreesMax : Agrees realMax maximum := by
  intro x t ht
  have h (ls : List Index) (a : ℤ) : ls.foldl (fun z i => max z (along x t i)) (t * (a : ℝ)) =
      t * ((ls.foldl (fun z i => max z (x i)) a : ℤ) : ℝ) := by
    induction ls generalizing a with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.foldl_cons, along]
      simpa only [Int.cast_max, mul_max_of_nonneg _ _ ht] using ih (max a (x i))
  exact h indices (x 0)

-- No direct input-to-output connection, bias, or third nonlinear layer is
-- present. Integer scalar combinations describe finite-width linear maps.
inductive First : Map7 → Prop where
  | pos (i : Index) : First (fun x => max 0 (x i))
  | neg (i : Index) : First (fun x => max 0 (-x i))
  | comparison (i j : Index) : First (fun x => max 0 (x j - x i))
  | add {f g} : First f → First g → First (fun x => f x + g x)
  | scale (c : ℤ) {f} : First f → First (fun x => (c : ℝ) * f x)

inductive TwoHidden : Map7 → Prop where
  | hinge {f} : First f → TwoHidden (fun x => max 0 (f x))
  | add {f g} : TwoHidden f → TwoHidden g → TwoHidden (fun x => f x + g x)
  | scale (c : ℤ) {f} : TwoHidden f → TwoHidden (fun x => (c : ℝ) * f x)

private theorem agrees_add {f g : Map7} {u v : Feature} (hf : Agrees f u) (hg : Agrees g v) :
    Agrees (fun x => f x + g x) (fun x => u x + v x) := by
  intro x t ht
  simp [hf x t ht, hg x t ht, mul_add]

private theorem agrees_scale {f : Map7} {u : Feature} (c : ℤ) (h : Agrees f u) :
    Agrees (fun x => (c : ℝ) * f x) (fun x => c * u x) := by
  intro x t ht
  simp [h x t ht, mul_left_comm]

private theorem liftFirst {g : Feature} (hg : Bounded.First g) :
    ∃ f : Map7, First f ∧ Agrees f g := by
  induction hg with
  | pos i =>
    refine ⟨_, .pos i, ?_⟩
    intro x t ht
    simp [along, posScale ht]
  | neg i =>
    refine ⟨_, .neg i, ?_⟩
    intro x t ht
    simp only [along, Int.cast_max, Int.cast_zero, Int.cast_neg, ← mul_neg, posScale ht]
  | comparison i j =>
    refine ⟨_, .comparison i j, ?_⟩
    intro x t ht
    simp only [along, Int.cast_max, Int.cast_zero, Int.cast_sub, ← mul_sub, posScale ht]
  | add _ _ hu hv =>
    obtain ⟨f, hf, ef⟩ := hu
    obtain ⟨g, hg, eg⟩ := hv
    exact ⟨_, .add hf hg, agrees_add ef eg⟩
  | scale c _ hu =>
    obtain ⟨f, hf, ef⟩ := hu
    exact ⟨_, .scale c hf, agrees_scale c ef⟩

private theorem liftTwo {g : Feature} (hg : Bounded.TwoHidden g) :
    ∃ f : Map7, TwoHidden f ∧ Agrees f g := by
  induction hg with
  | hinge h =>
    obtain ⟨f, hf, ef⟩ := liftFirst h
    refine ⟨_, .hinge hf, ?_⟩
    intro x t ht
    simp [ef x t ht, posScale ht]
  | add _ _ hu hv =>
    obtain ⟨f, hf, ef⟩ := hu
    obtain ⟨g, hg, eg⟩ := hv
    exact ⟨_, .add hf hg, agrees_add ef eg⟩
  | scale c _ hu =>
    obtain ⟨f, hf, ef⟩ := hu
    exact ⟨_, .scale c hf, agrees_scale c ef⟩

/-- Exact finite-data interpolation by a real-input, integer-weight,
zero-bias two-hidden-layer ReLU network on entire nonnegative real rays. -/
theorem interpolate_rays (xs : List Input) :
    ∃ f : Map7, TwoHidden f ∧ ∀ x ∈ xs, ∀ t : ℝ, 0 ≤ t →
      f (fun i => t * (x i : ℝ)) = realMax (fun i => t * (x i : ℝ)) := by
  obtain ⟨g, hg, hmax⟩ := Bounded.finite_samples xs
  obtain ⟨f, hf, eq⟩ := liftTwo hg
  refine ⟨f, hf, fun x hx t ht => ?_⟩
  change f (along x t) = realMax (along x t)
  rw [eq x t ht, agreesMax x t ht, hmax x hx]

-- A real-input description of the restricted anchored comparison family.
def anchorGate (k : Fin 6) (x : Row) : ℝ :=
  let marginR (j : Index) := max 0 (x j - x 0)
  max 0 (marginR 1 - ((competitors.take k.val).map marginR).sum)

inductive Anchors : Map7 → Prop where
  | one : Anchors (fun _ => 1)
  | coord (i : Index) : Anchors (fun x => x i)
  | gate (p : Relabel) (k : Fin 6) :
      Anchors (fun x => anchorGate k (fun i => x (p.image i)))
  | add {f g} : Anchors f → Anchors g → Anchors (fun x => f x + g x)
  | scale (c : ℤ) {f} : Anchors f → Anchors (fun x => (c : ℝ) * f x)

private theorem castGate (k : Fin 6) (x : Input) :
    ((baseGate k x : ℤ) : ℝ) = anchorGate k (fun i => (x i : ℝ)) := by
  simp [baseGate, anchorGate, sumOver, margin, Int.cast_list_sum, List.map_map,
        Function.comp_def]

private theorem restrictAnchors {f : Map7} (hf : Anchors f) :
    ∃ g : Feature, AnchoredSpan g ∧ ∀ x : Input, f (fun i => (x i : ℝ)) = (g x : ℝ) := by
  induction hf with
  | one => exact ⟨_, .one, fun _ => by simp⟩
  | coord i => exact ⟨_, .coord i, fun _ => rfl⟩
  | gate p k =>
    refine ⟨_, .gate p k, fun x => ?_⟩
    exact (castGate k (fun i => x (p.image i))).symm
  | add _ _ hu hv =>
    obtain ⟨u, hu, eu⟩ := hu
    obtain ⟨v, hv, ev⟩ := hv
    exact ⟨_, .add hu hv, fun x => by simp [eu x, ev x]⟩
  | scale c _ hu =>
    obtain ⟨u, hu, eu⟩ := hu
    exact ⟨_, .scale c hu, fun x => by simp [eu x]⟩

/-- Anchored-comparison obstruction stated on all real inputs. -/
theorem anchors_not_max_multiple (c : ℤ) (hc : c ≠ 0) :
    ¬ Anchors (fun x => (c : ℝ) * realMax x) := by
  intro h
  obtain ⟨g, hg, eq⟩ := restrictAnchors h
  apply no_nonzero_multiple c hc
  have eq' : g = (fun x => c * maximum x) := by
    funext x
    have hmax := agreesMax x 1 zero_le_one
    change realMax (fun i => 1 * (x i : ℝ)) = 1 * (maximum x : ℝ) at hmax
    simp only [one_mul] at hmax
    have e := eq x
    change (c : ℝ) * realMax (fun i => (x i : ℝ)) = (g x : ℝ) at e
    rw [hmax] at e
    exact_mod_cast e.symm
  rwa [← eq']

#print axioms interpolate_rays
#print axioms anchors_not_max_multiple
end Max7.RealModel
