module

public import SignBudget.Matching
public import SignBudget.RationalScore

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace MF01

/-- The two closed intervals in the source problem. -/
def band (δ : ℝ) := Icc (-1) (-δ) ∪ Icc δ 1

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else if x = 0 then 0 else 1

def deviations (p : Poly) (δ : ℝ) :=
  (fun x => |p.eval x - sgn x|) '' band δ

def worst (p : Poly) (δ : ℝ) := sSup (deviations p δ)

def optimal (m : ℕ) (δ : ℝ) := sInf (Set.image (fun p => worst p δ) {p | Feasible m p})

variable {m : ℕ} {δ : ℝ}

theorem deviations_eq (p : Poly) (hd : 0 < δ) :
    deviations p δ =
      ((fun x => |p.eval x + 1|) '' Icc (-1) (-δ)) ∪
      ((fun x => |p.eval x - 1|) '' Icc δ 1) := by
  rw [deviations,band,image_union]
  congr 1
  · apply Set.image_congr
    intro x hx
    have h : x < 0 := lt_of_le_of_lt hx.2 (by linarith)
    simp [sgn,h]
  · apply Set.image_congr
    intro x hx
    have h : 0 < x := hd.trans_le hx.1
    simp [sgn,h.not_gt,h.ne']

theorem worst_is_max (p : Poly) (hd : 0 < δ) (h1 : δ < 1) :
    IsGreatest (deviations p δ) (worst p δ) := by
  have h : IsCompact (deviations p δ) := by
    rw [deviations_eq p hd]
    exact (isCompact_Icc.image ((p.continuous.add continuous_const).abs)).union
      (isCompact_Icc.image ((p.continuous.sub continuous_const).abs))
  have hn : (deviations p δ).Nonempty :=
    Set.image_nonempty.mpr ⟨1,Or.inr ⟨h1.le,le_rfl⟩⟩
  exact ⟨h.sSup_mem hn, fun _ he => le_csSup h.bddAbove he⟩

theorem worst_fits (p : Poly) (hd : 0 < δ) (h1 : δ < 1) :
    Fits p δ (worst p δ) := by
  have h := worst_is_max p hd h1
  obtain ⟨x,_,he⟩ := h.1
  refine ⟨he ▸ abs_nonneg _, ?_⟩
  intro z hz
  have h' := h.2
  rw [deviations_eq p hd] at h'
  exact ⟨h' (Or.inr ⟨z,hz,rfl⟩), h' (Or.inl ⟨-z,⟨neg_le_neg hz.2,neg_le_neg hz.1⟩,rfl⟩)⟩

theorem worst_le {p : Poly} {ε : ℝ} (hd : 0 < δ) (h1 : δ < 1) (hf : Fits p δ ε) :
    worst p δ ≤ ε := by
  have h := (worst_is_max p hd h1).1
  rw [deviations_eq p hd] at h
  rcases h with ⟨x,hx,he⟩|⟨x,hx,he⟩
  · have q := (hf.2 (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩).2
    rw [neg_neg] at q
    exact he ▸ q
  · exact he ▸ (hf.2 x hx).1

theorem optimal_eq (m : ℕ) (hd : 0 < δ) (h1 : δ < 1) : optimal m δ = E m δ := by
  apply le_antisymm
  · apply le_E
    intro p hp ε he
    have hb : BddBelow (Set.image (fun q => worst q δ) {q | Feasible m q}) := by
      refine ⟨0,?_⟩
      rintro _ ⟨q,_,rfl⟩
      exact (worst_fits q hd h1).1
    exact le_trans (csInf_le hb ⟨p,hp,rfl⟩) (worst_le hd h1 he)
  · apply le_csInf (Set.image_nonempty.mpr ⟨0, feasible_zero m⟩)
    rintro _ ⟨p,hp,rfl⟩
    exact E_le hp (worst_fits p hd h1)

open Pencil

/-- Formula with a symbolic rational score and no trigonometric inputs.
Substitute the gap before testing coefficients for vanishing. -/
def A (m : ℕ) (δ : ℝ) : ℝ :=
  let F := MvPolynomial.map (Center.atGap δ) (rationalScore m (2^m))
  (locate F) ^ ((↑(2*2^m : ℕ) : ℝ)⁻¹)

theorem A_eq (m : ℕ) (δ : ℝ) : A m δ = estimate m δ := by
  unfold A estimate scaleAt
  rw [rationalScore_eq]

/-- Matching bounds on the infimum of the actual maxima. -/
theorem bounds (m : ℕ) (hd : 0 < δ) (h1 : δ < 1) :
    0 < A m δ ∧ A m δ / (2:ℝ)^((2*(m:ℝ)+5)/2^(m+1)) ≤ optimal m δ ∧
      optimal m δ ≤ A m δ := by
  rw [A_eq,optimal_eq m hd h1]
  exact matching m hd h1

/-- The relative error tends uniformly to zero on the full open gap interval. -/
theorem asymptotic :
    TendstoUniformlyOn (fun m δ => A m δ / optimal m δ)
      (fun _ => (1:ℝ)) atTop (Ioo 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform_equivalent ε he] with m hm
  intro δ hδ
  rw [A_eq,optimal_eq m hδ.1 hδ.2]
  exact hm δ hδ

end MF01
end SignBudget
