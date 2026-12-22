module

public import StructureCompetition.PencilSelection.Logarithms

/-!
# The quartic identity excludes the direct sixteen history

PAIR-OBSTRUCTION.md §2. The same logarithmic relation applies to
both orders and to a difference of two products of type 16+8.
The lower quartic is allowed to vary independently of the first one.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V U : Reg} {H S F G p q : ℝ[X]}

theorem SixteenModel.direct_zero (h : SixteenModel U V H S)
    (hf : F ∈ overSixteen U S) (hg : G ∈ overSixteen U S) (hs : StandardPair F G) :
    chi F G = 0 := by
  obtain ⟨R,Q,hR,h₁,hQ,h₂,h₃⟩ := h.direct_pair hf hg hs
  have hr : logDrops 8 R = logDrops 8 H :=
    logDrops_eq (k := 1) (by decide) (by rwa [aligned_one])
  have hu : logDrops 16 S = logDrops 8 H + logDrops 8 H := by
    have hm := aligned_mono (i := 2) (j := 3) (by decide) h.square
    exact (logDrops_eq (by decide : 0 < 3) hm).trans
      (logDrops_mul (i := 2) (j := 2) (by decide) (by decide) h.octic h.octic)
  have h₄ : logDrops 24 F = logDrops 16 S + logDrops 8 R := by
    have hm := aligned_mono (i := 4) (j := 5) (by decide) h₂
    exact (logDrops_eq (by decide : 0 < 5) hm).trans
      (logDrops_mul (i := 4) (j := 2) (by decide) (by decide) h.top hR)
  have h₅ : logDrops 20 G = logDrops 16 S + logDrops 4 Q :=
    (logDrops_eq (by decide : 0 < 4) h₃).trans (logDrops_mul (i := 4) (j := 1) (by decide) (by decide) h.top hQ)
  have eq : logDrops 20 G - (2/3:ℝ) • logDrops 24 F = logDrops 4 Q := by
    rw [h₄,h₅,hu,hr]
    module
  rw [chi,eq]
  exact logDrops_quartic hQ

theorem SixPair.direct_zero {A : SixPair V} (ht : A.prefixData.T.height = 16)
    (hd : A.direct) (hf : F ∈ A.output) (hg : G ∈ A.output)
    (hs : StandardPair F G) (hc : F.coeff 23 = 0) : chi F G = 0 := by
  have hz := (A.center (by omega) hf hg hs hc).1
  obtain ⟨H,hH⟩ := A.prefixData.mean_octic ht hz
  exact hH.direct_zero (A.over hH hd hf) (A.over hH hd hg) hs

theorem CoeffLimit.chi {f g : ℕ → ℝ[X]} (hf : CoeffLimit f F) (hg : CoeffLimit g G) :
    Tendsto (fun n => chi (f n) (g n)) atTop (𝓝 (chi F G)) := by
  have cross {x : ℕ → ℝ[X]} {X : ℝ[X]} (h : CoeffLimit x X) (k : ℕ) :
      Tendsto (fun n => logDrops k (x n)) atTop (𝓝 (logDrops k X)) := by
    simp only [logDrops,logRows,head_coeff]
    exact (h _).prodMk_nhds ((h _).prodMk_nhds ((h _).sub ((h _).mul (h _))))
  have ht := (cross hg 20).sub ((cross hf 24).const_smul (2/3:ℝ))
  exact ht.snd_nhds.snd_nhds.add (ht.fst_nhds.mul ht.snd_nhds.fst_nhds)

end
end StructureCompetition.PencilSelection
