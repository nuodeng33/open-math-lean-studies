module

public import LogRank.GradeNormalizeLow

/-! Project onto actual evaluation vectors trimmed by both bounds.
A single frame at the anchor controls every column, including omitted labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Compression Rounds
open scoped Classical
variable {X Y Z : Type} {k d B b m : ℕ} {w : Z → ℕ} {z : X → Z → ℝ}
    {g : X → Y → Bool} {T : X → Finset Y} [Fintype Z]

private theorem choose_column (hb : 2 ≤ b) (hk : k ≤ d) (x : X) (y : Y)
    (h : y ∈ T x → Fits g z w b m k B x y) :
    ∃ f : Key Z d → ℝ, Normalized g z T b m k x y f ∧ Low w B f ∧
      ∀ i, Jet.eval (z i-z x) ⬝ᵥ f =
        (if y ∈ T x then ((b:ℝ)^m)⁻¹ else 0) * (Paths.signed g i y - Paths.signed g x y) := by
  by_cases hy : y ∈ T x
  · obtain ⟨f,hf,he,hl,hv⟩ := h hy
    let u := ((b:ℝ)^m)⁻¹ • Square.prolong (D := d) f
    have hu (i : X) : Jet.eval (z i-z x) ⬝ᵥ u =
        ((b:ℝ)^m)⁻¹ * (Paths.signed g i y - Paths.signed g x y) := by
      unfold u
      rw [dotProduct_smul,smul_eq_mul,prolong_eval hk,hv]
    refine ⟨u,⟨?_,?_,?_,?_,fun _ => hu⟩,(hl.prolong d).smul _,?_⟩
    · intro a ha
      simp only [u,Pi.smul_apply,prolong_deg d f a ha,smul_zero]
    · have hz : Square.prolong f (empty Z d) = f (empty Z k) := prolong_of hk f (empty Z k)
      simp only [u,Pi.smul_apply,hz,hf,smul_zero]
    · unfold u
      rw [Square.en_factor,prolong_en hk]
      exact degree_energy he rfl hb
    · intro i
      rw [hu]
      exact two_values g b m x y i
    intro i
    rw [ite_eq_left hy,hu]
  refine ⟨0,⟨fun _ _ => rfl,rfl,by simp [en],fun _ => Or.inl (dotProduct_zero _),
    fun h => (hy h).elim⟩,fun _ _ => rfl,fun i => ?_⟩
  rw [ite_eq_right hy,dotProduct_zero,zero_mul]

variable [Fintype X]

theorem trim_both (z : X → Z → ℝ) (x : X) (f : Y → Key Z d → ℝ)
    (hk : ∀ y, DegreeLE (f y) k) (hl : ∀ y, Low w B (f y)) :
    ∃ u : Y → Key Z d → ℝ,
      listRank u = listRank (fun y i => Jet.eval (z i-z x) ⬝ᵥ f y) ∧
      ∀ y, DegreeLE (u y) k ∧ Low w B (u y) ∧ en (u y) ≤ en (f y) ∧
      u y (empty Z d) = f y (empty Z d) ∧
      ∀ i, Jet.eval (z i-z x) ⬝ᵥ u y = Jet.eval (z i-z x) ⬝ᵥ f y := by
  let v (i : X) : Key Z d → ℝ := low w B (trimEval k (z i-z x))
  obtain ⟨D⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range v))
  let u (y : Y) := D.op *ᵥ f y
  have hm (y : Y) : u y ∈ Submodule.span ℝ (Set.range v) := D.image.le ⟨f y,rfl⟩
  have hv (i : X) : DegreeLE (v i) k := by
    intro a ha
    simp [v,low,trimEval_degree k _ a ha]
  have hd (y : Y) : DegreeLE (u y) k := span_degree hv (hm y)
  have hw (y : Y) : Low w B (u y) := span_low (u := v) (fun _ => low_low w B _) (hm y)
  have ht (y : Y) (i : X) : v i ⬝ᵥ u y = Jet.eval (z i-z x) ⬝ᵥ f y := by
    have hi : v i ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨i,rfl⟩
    rw [show u y = D.op *ᵥ f y from rfl,Compression.adjoint,D.trans,D.fix hi]
    exact ((hl y).dot _).trans (trimEval_dot _ (hk y))
  have he (y : Y) (i : X) : Jet.eval (z i-z x) ⬝ᵥ u y = Jet.eval (z i-z x) ⬝ᵥ f y := by
    rw [← ht y i,← trimEval_dot _ (hd y)]
    exact ((hw y).dot _).symm
  refine ⟨u,?_,fun y => ⟨hd y,hw y,dim_frame_short D (f y),?_,he y⟩⟩
  · rw [listRank_measure v u hm]
    simp only [ht]
  simpa only [sub_self,eval_zero,one_dot] using he y x

theorem normalize_to (hb : 2 ≤ b) (hk : k ≤ d) (x : X)
    (h : ∀ y ∈ T x, Fits g z w b m k B x y) :
    ∃ f : Y → Key Z d → ℝ, listRank f ≤ (Paths.signed g).rank ∧
      ∀ y, Normalized g z T b m k x y (f y) ∧ Low w B (f y) := by
  choose f hn hl he using fun y => choose_column hb hk x y (h y)
  let a (y : Y) := if y ∈ T x then ((b:ℝ)^m)⁻¹ else 0
  obtain ⟨u,hu,hfit⟩ := trim_both z x f (fun y => (hn y).degree) hl
  simp only [he] at hu
  refine ⟨u,hu.trans_le (listRank_anchored (Paths.signed g) x a),fun y => ?_⟩
  obtain ⟨hd,hw,hc,hz,hv⟩ := hfit y
  refine ⟨⟨hd,hz.trans (hn y).at_zero,hc.trans (hn y).energy,?_,?_⟩,hw⟩
  · intro i
    rw [hv]
    exact (hn y).values i
  intro hy i
  rw [hv]
  exact (hn y).exact_on hy i

theorem normalize (hb : 2 ≤ b) (x : X)
    (h : ∀ y ∈ T x, Fits g z w b m k B x y) :
    ∃ f : Y → Key Z (2*k) → ℝ, listRank f ≤ (Paths.signed g).rank ∧
      ∀ y, Normalized g z T b m k x y (f y) ∧ Low w B (f y) :=
  normalize_to hb (by omega) x h

end LogRank.Grade
