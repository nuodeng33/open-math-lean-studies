module

public import LogRank.GradeProject
public import LogRank.SmallTestRank

/-! Support under the operations on polynomial coefficients, and a
graded version of exact representation of sign differences. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment Compression Rounds
open scoped Classical
variable {X Y Z I : Type} {k d G B b m : ℕ} {w : Z → ℕ} {z : X → Z → ℝ}
    {g : X → Y → Bool} {x : X} {y : Y} {f q : Key Z d → ℝ}

theorem wt_unit (a : Key Z d) : wt (fun _ => 1) a = a.val.length := by
  unfold wt
  induction a.val with
  | nil => rfl
  | cons l s ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]

theorem Low.mono (h : Low w B f) (hg : B ≤ G) : Low w G f :=
  fun a ha => h a (hg.trans_lt ha)

theorem Low.smul (h : Low w B f) (c : ℝ) : Low w B (c • f) := by
  intro a ha
  rw [Pi.smul_apply,h a ha,smul_zero]

theorem Low.add (hf : Low w B f) (hq : Low w B q) : Low w B (f+q) := by
  intro a ha
  rw [Pi.add_apply,hf a ha,hq a ha,zero_add]

theorem Low.le (h : Low w B f) (a : Key Z d) (ha : f a ≠ 0) : wt w a ≤ B :=
  le_of_not_gt (fun hg => ha (h a hg))

theorem Low.prolong (h : Low w B f) (k : ℕ) : Low w B (Square.prolong (D := k) f) := by
  intro a ha
  unfold Square.prolong
  split
  · next hlen => exact h ⟨a.val,hlen⟩ ha
  rfl

theorem span_low {u : X → Key Z d → ℝ} (h : ∀ i, Low w B (u i))
    (hf : f ∈ Submodule.span ℝ (Set.range u)) : Low w B f := by
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact h i
  | zero => exact fun _ _ => rfl
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul c _ _ hu => exact hu.smul c

variable [Fintype Z]

theorem Low.concat (hf : Low w B f) (hq : Low w G q) :
    Low w (B+G) (Jet.concat f q) := by
  intro u hu
  change (∑ i, merge Z d u i * tens f q i) = 0
  refine sum_eq_zero ?_
  rintro ⟨a,c⟩ _
  by_cases ha : f a = 0
  · simp [tens,ha]
  by_cases hc : q c = 0
  · simp [tens,hc]
  rw [merge_zero u a c ?_,zero_mul]
  intro he
  have hg : wt w u = wt w a + wt w c := by
    simp only [wt,he,List.map_append,List.sum_append]
  rw [hg] at hu
  exact hu.not_ge (Nat.add_le_add (hf.le a ha) (hq.le c hc))

theorem Low.dot_congr (hf : Low w B f) {u v : Key Z d → ℝ}
    (he : ∀ a, wt w a ≤ B → u a = v a) : u ⬝ᵥ f = v ⬝ᵥ f := by
  apply sum_congr rfl
  intro a _
  rcases le_or_gt (wt w a) B with ha|ha
  · rw [he a ha]
  rw [hf a ha,mul_zero,mul_zero]

theorem Low.dot (hf : Low w B f) (u : Key Z d → ℝ) : low w B u ⬝ᵥ f = u ⬝ᵥ f :=
  hf.dot_congr (fun _ ha => low_eq w B u ha)

/-- A sign difference represented within both the physical and weighted bounds. -/
def Fits (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ)
    (b m k B : ℕ) (x : X) (y : Y) : Prop :=
  ∃ f : Key Z k → ℝ, f (empty Z k) = 0 ∧ en f ≤ ((b:ℝ)^m)^2 ∧ Low w B f ∧
    ∀ i, Jet.eval (z i-z x) ⬝ᵥ f = Paths.signed g i y - Paths.signed g x y

theorem fits_start (h : Represents g z b m k x y) :
    Fits g z (fun _ => 1) b m k k x y := by
  obtain ⟨u,hu,he,hv⟩ := h
  refine ⟨u,hu,he,?_,hv⟩
  intro a ha
  exact (ha.not_ge ((wt_unit a).trans_le a.property)).elim

theorem Fits.represents (h : Fits g z w b m k B x y) : Represents g z b m k x y := by
  obtain ⟨u,hu,he,_,hv⟩ := h
  exact ⟨u,hu,he,hv⟩

end LogRank.Grade
