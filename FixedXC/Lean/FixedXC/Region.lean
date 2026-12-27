module

public import FixedXC.Combine

/-! A nonnegative representation on a specified domain. The dictionary is
fixed on all rows, including rows outside the domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share
open PolygonXC.Share.Dictionary

variable {X Y G H I : Type} [Fintype G] [Fintype H] {b : ℕ}

def On (D : Dictionary X G) (R : X → Prop) (f : X → ℝ) : Prop :=
  ∃ a : G → ℝ, (∀ g, 0 ≤ a g) ∧ ∀ x, R x → f x = ∑ j, D.row x j * a j

def blank (X G : Type) : Dictionary X G := ⟨fun _ _ => 0, fun _ _ => le_rfl⟩

def pull (D : Dictionary X G) (v : Y → X) (a : Y → ℝ) (ha : ∀ y, 0 ≤ a y) :
    Dictionary Y G where
  row y j := a y * D.row (v y) j
  nn y _ := mul_nonneg (ha y) (D.nn _ _)

namespace On
variable {D : Dictionary X G} {E : Dictionary X H}
  {R : X → Prop} {f g : X → ℝ}

theorem of_rep (h : D.Represents f) (R : X → Prop) : On D R f := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha, fun x _ => he x⟩

theorem zero (D : Dictionary X G) {f : X → ℝ} (hf : ∀ x, R x → f x = 0) : On D R f :=
  ⟨0, fun _ => le_rfl, fun x hx => by simp [hf x hx]⟩

theorem congr (h : On D R f) (he : ∀ x, R x → g x = f x) : On D R g := by
  obtain ⟨a,ha,he'⟩ := h
  exact ⟨a,ha,fun x hx => (he x hx).trans (he' x hx)⟩

theorem add (h : On D R f) (h' : On E R g) :
    On (D.join E) R (fun x => f x + g x) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,he'⟩ := h'
  refine ⟨Sum.elim a b,Sum.rec ha hb,fun x hx => ?_⟩
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (he x hx) (he' x hx)

theorem left (h : On D R f) (E : Dictionary X H) :
    On (D.join E) R f :=
  (h.add (zero E (f := 0) (fun _ _ => rfl))).congr (fun _ _ => (add_zero _).symm)

theorem right (h : On E R f) (D : Dictionary X G) :
    On (D.join E) R f :=
  ((zero D (f := 0) (fun _ _ => rfl)).add h).congr (fun _ _ => (zero_add _).symm)

theorem member [Fintype I] (V : I → Dictionary X G) (i : I) (h : On (V i) R f) :
    On (family V) R f := by
  obtain ⟨a,ha,he⟩ := h
  have e : (family V).Represents (fun x => ∑ j, (V i).row x j * a j) :=
    represents_family V i ⟨a,ha,fun _ => rfl⟩
  exact (of_rep e R).congr he

theorem small (h : On D R f) [DecidablePred R] :
    (padded D R id).Represents (fun x => if R x then f x else 0) := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,fun x => ?_⟩
  by_cases hx : R x
  · simpa [padded,hx] using he x hx
  · simp [padded,hx]

theorem lift (h : On D R f) {S : Y → Prop} (v : Y → X) (hv : ∀ y, S y → R (v y))
    (a : Y → ℝ) (ha : ∀ y, 0 ≤ a y) : On (pull D v a ha) S (fun y => a y * f (v y)) := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b,hb,fun y hy => ?_⟩
  simp only [pull,he _ (hv y hy),Finset.mul_sum,mul_assoc]

end On

theorem pad_exists (D : Dictionary X G) (hb : Fintype.card G ≤ b) :
    ∃ E : Dictionary X (Fin b), ∀ (R : X → Prop) (f : X → ℝ), On D R f → On E R f := by
  let T := {f : X → ℝ // D.Represents f}
  obtain ⟨U,hU,h⟩ := D.width (M := fun x (f : T) => f.val x) hb (fun f => f.property)
  refine ⟨⟨U,hU⟩,fun R f hf => ?_⟩
  obtain ⟨a,ha,he⟩ := hf
  let g : T := ⟨(fun x => ∑ j, D.row x j * a j),a,ha,fun _ => rfl⟩
  obtain ⟨v,hv,hv'⟩ := h g
  exact ⟨v,hv,fun x hx => (he x hx).trans (hv' x)⟩

def byRow [DecidableEq I] (D : I → Dictionary X G) : Dictionary (I × X) (I × G) :=
  family fun i => padded (D i) (fun v : I × X => v.1 = i) Prod.snd

theorem on_byRow [DecidableEq I] [Fintype I] {D : I → Dictionary X G}
    {R : I → Prop} {S : X → Prop} {f : I × X → ℝ}
    (h : ∀ i, R i → On (D i) S (fun x => f (i,x))) :
    On (byRow D) (fun v => R v.1 ∧ S v.2) f := by
  classical
  have hs (i) : ∃ a : G → ℝ, (∀ j, 0 ≤ a j) ∧
      ∀ x, R i → S x → f (i,x) = ∑ j, (D i).row x j * a j := by
    by_cases hi : R i
    · obtain ⟨a,ha,he⟩ := h i hi
      exact ⟨a,ha,fun x _ hx => he x hx⟩
    · exact ⟨0,fun _ => le_rfl,fun _ hn => (hi hn).elim⟩
  choose a ha he using hs
  refine ⟨fun v => a v.1 v.2,fun _ => ha _ _,?_⟩
  rintro ⟨i,x⟩ ⟨hi,hx⟩
  rw [Fintype.sum_prod_type]
  simpa [byRow,family,padded,ite_mul,← Finset.ite_sum_zero] using he i x hi hx

end FixedXC.Power
