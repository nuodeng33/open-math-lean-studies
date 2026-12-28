module

public import StructureCompetition.CubicMenus.Cover

/-!
# Private cubic targets among all components

A strict outlier forces its letter, including in words whose closed
outputs are dominated by some cut. A flat spectrum of n outliers
therefore identifies exactly one original component.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a t u : ℝ}

/-- Membership in any closed component output forces the whole cut word. -/
theorem flat_component_iff (ha : 0 < a) (hu : 2*a^3 < u) (p : Fin (n+1))
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly a)))) :
    let P := OddPosLeadPoly.cubicPoly a
    let Y := HermitianMat.diag (𝕜 := 𝕜) (flat n p.val (n-p.val) u u)
    Y ∈ closure (compOutputs P c) ↔ componentWord P c = cutWord ha p := by
  intro P Y
  rw [closure_compOutputs_eq_wordBox]
  constructor
  · intro h
    have h0 : 0 ≤ u := (show 0 < 2*a^3 by positivity).le.trans hu.le
    funext i
    have he := (mem_cubic_range ha (componentWord P c i) _).mp (h i)
    rw [show Y.sortedEig = flat n p.val (n-p.val) u u from
      HermitianMat.sortedEig_diag (flat_mono h0 h0)] at he
    apply Fin.ext
    by_cases hi : i.val < n-p.val
    · rw [cutWord,ite_eq_left hi]
      rw [flat,ite_eq_left hi] at he
      exact of_not_not fun hne => (not_le.mpr (neg_lt_neg hu)) (he.2 hne)
    · rw [cutWord,ite_eq_right hi]
      rw [flat,ite_eq_right hi,ite_eq_left (le_of_not_gt hi)] at he
      exact of_not_not fun hne => hu.not_ge (he.1 hne)
  · intro h
    rw [h,cutWord_box]
    exact (flat_private 𝕜 p p (by positivity) hu).mpr rfl

/-- Every other component closure misses this unit target, including nonmaximal ones. -/
theorem private_sphere_unique (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) (ha : 0 < a) (ht : 0 < t)
    (hsmall : 2*a^3 < (n:ℝ)^(-(1/t))) (p : Fin (n+1)) :
    let P := OddPosLeadPoly.cubicPoly a
    let u := (n:ℝ)^(-(1/t))
    let Y := HermitianMat.diag (𝕜 := 𝕜) (flat n p.val (n-p.val) u u)
    MatrixPolynomial.schattenNorm t Y = 1 ∧
    ∃ c, closure (compOutputs P c) = cut (2*a^3) p ∧
      ∀ d, Y ∈ closure (compOutputs P d) ↔ d = c := by
  intro P u Y
  obtain ⟨c,hc,he⟩ := component_of_cut (𝕜 := 𝕜) ha p
  refine ⟨(private_sphere_cuts 𝕜 hn ha ht hsmall p).1,c,he,fun d => ?_⟩
  refine (flat_component_iff ha hsmall p d).trans ?_
  exact ⟨fun h => (componentWord_bijective P).1 (Subtype.ext (h.trans hc.symm)),by rintro rfl; exact hc⟩

/-- In particular even a dominated output strictly below a cut misses the private target. -/
theorem private_sphere_excludes_nonmaximal (hn : 0 < n) (ha : 0 < a) (ht : 0 < t)
    (hsmall : 2*a^3 < (n:ℝ)^(-(1/t))) (p : Fin (n+1))
    (d : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly a))))
    (hd : closure (compOutputs (OddPosLeadPoly.cubicPoly a) d) ∉
      (OddPosLeadPoly.cubicPoly a).maximalClosedOutputs 𝕜 n) :
    let u := (n:ℝ)^(-(1/t))
    HermitianMat.diag (flat n p.val (n-p.val) u u) ∉
      closure (compOutputs (OddPosLeadPoly.cubicPoly a) d) := by
  intro u h
  obtain ⟨_,c,hc,hunique⟩ := private_sphere_unique 𝕜 hn ha ht hsmall p
  apply hd
  rw [(hunique d).mp h,hc,cubic_maximal_closed_outputs 𝕜 ha]
  exact Set.mem_range_self p

/-- At equality and above, every prescribed flat sign pattern lies in every cut. -/
theorem flat_sphere_all_cuts (𝕜 : Type*) [RCLike 𝕜] (ha : 0 < a)
    (hle : (n:ℝ)^(-(1/t)) ≤ 2*a^3) (p q : Fin (n+1)) :
    let u := (n:ℝ)^(-(1/t))
    HermitianMat.diag (𝕜 := 𝕜) (flat n p.val (n-p.val) u u) ∈ cut (2*a^3) q := by
  intro u
  have hu : 0 ≤ u := by unfold u; positivity
  have hb : 0 ≤ 2*a^3 := by positivity
  have h : u ≤ 2*a^3 := hle
  rw [mem_cut_iff,HermitianMat.sortedEig_diag (flat_mono hu hu)]
  intro i
  unfold flat
  split_ifs <;> constructor <;> intro _ <;> linarith

/-- For these particular unit targets the strict band condition is also necessary. -/
theorem private_sphere_unique_iff (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) (ha : 0 < a)
    (ht : 0 < t) (p : Fin (n+1)) :
    let P := OddPosLeadPoly.cubicPoly a
    let u := (n:ℝ)^(-(1/t))
    let Y := HermitianMat.diag (𝕜 := 𝕜) (flat n p.val (n-p.val) u u)
    (∃! c, Y ∈ closure (compOutputs P c)) ↔ 2*a^3 < u := by
  intro P u Y
  constructor
  · rintro ⟨c,_,huniq⟩
    by_contra! hle
    have hc (q : Fin (n+1)) : closure (compOutputs P c) = cut (2*a^3) q := by
      obtain ⟨d,_,he⟩ := component_of_cut (𝕜 := 𝕜) ha q
      have hd : Y ∈ closure (compOutputs P d) := he.symm ▸ flat_sphere_all_cuts 𝕜 ha hle p q
      exact (huniq d hd) ▸ he
    have he := (cut_subset_iff 𝕜 (by positivity : 0 ≤ 2*a^3) 0 (Fin.last n)).mp
      ((hc 0).symm.trans (hc (Fin.last n))).subset
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_last] at hv
    omega
  · intro hsmall
    obtain ⟨_,c,_,hu⟩ := private_sphere_unique 𝕜 hn ha ht hsmall p
    exact ⟨c,(hu c).mpr rfl,fun d hd => (hu d).mp hd⟩

end StructureCompetition.CubicMenus
