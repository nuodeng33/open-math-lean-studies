import ParitySingleProjectionLimit

/-! One actually oriented pair with identical pre-masks. Keep exact
curvature, chord and finite-mask errors; the switch, if any, is between
this pair and the next pair. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Finset Filter Real
open scoped Topology
attribute [local irreducible] live
set_option maxRecDepth 4096

def chordGrad (F : Finset Site) (t : Site) (r : ℝ) : Hidden :=
  (1-r) • gradient0 F + r • gradient0 (insert t F)

theorem dot_chordGrad (F : Finset Site) (t : Site) (r : ℝ) (V : Hidden) :
    dot (chordGrad F t r) V =
      (1-r)*dot (gradient0 F) V + r*dot (gradient0 (insert t F)) V := by
  rw [chordGrad,dot_add_left,dot_smul_left,dot_smul_left]

theorem general_hinge_chord {F : Finset Site} {t : Site} (ht : t ∉ F)
    (V W : State)
    (hV : live L (u V) = if 0 < g (u V) t then insert t F else F)
    (hW : live L (u W) = if 0 < g (u W) t then insert t F else F) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, grad0 W-grad0 V =
      dot (chordGrad F t s) (u W-u V) := by
  obtain ⟨s,hs,h⟩ := hinge_chord (g (u V) t) (g (u W) t)
  refine ⟨s,hs,?_⟩
  rw [grad0_single_hinge W ht hW,grad0_single_hinge V ht hV,
    dot_chordGrad,insert_grad ht,dot_add_left,dot_smul_left,dot_sub_right,dot_sub_right,
    dot_head_gate,dot_head_gate]
  linear_combination coeff0 t*h

def pairGradError (M : Finset Site) (V W : State) : Hidden :=
  (gradient V M-gradient0 M)-(|a W| / |a V|) • (gradient W M-gradient0 M)

theorem exact_pair_hidden {η σ : ℝ} (M : Finset Site) {V W Z : State}
    (hW : W=update L eps η V) (hZ : Z=update L eps η W)
    (hv : live L (u V)=M) (hw : live L (u W)=M)
    (hp : a V=σ*|a V|) (hn : a W=-σ*|a W|) (ha : a V≠0) :
    u Z-u V = (η*σ*(|a V|-|a W|)) • gradient0 M +
      (η*σ*|a V|) • pairGradError M V W := by
  have hx : u W=u V+(η*a V) • gradient V M := by
    rw [hW]
    exact (hidden_step_gradient η V).trans (by rw [hv])
  have hy : u Z=u W+(η*a W) • gradient W M := by
    rw [hZ]
    exact (hidden_step_gradient η W).trans (by rw [hw])
  have hab : |a V|≠0 := (abs_pos.mpr ha).ne'
  rw [hy,hx]
  simp only [pairGradError]
  -- Rewrite the readouts only in the two increments, not inside absolute values.
  rw [show η*a V=η*(σ*|a V|) from congrArg (fun q : ℝ => η*q) hp,
      show η*a W=η*(-σ*|a W|) from congrArg (fun q : ℝ => η*q) hn]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    field_simp [hab] <;> ring
  · apply Prod.ext <;>
      simp only [Prod.snd_add,Prod.snd_sub,Prod.smul_snd,Prod.fst_add,Prod.fst_sub,
        Prod.smul_fst,smul_eq_mul] <;>
      field_simp [hab] <;> ring

theorem exact_oriented_hinge_step {η σ : ℝ} (hσ : σ^2=1) {M : Finset Site}
    {V W : State} (hW : W=update L eps η V)
    (hV : live L (u V)=M) (hw : live L (u W)=M) (hp : a V=σ*|a V|) :
    η*σ*(grad0 W-grad0 V)=η^2*|a V| * dot (gradient0 M) (gradient V M) := by
  have hU : u W=u V+(η*a V) • gradient V M := by
    rw [hW]
    exact (hidden_step_gradient η V).trans (by rw [hV])
  rw [grad0_dot_live W,grad0_dot_live V,hw,hV,hU]
  rw [dot_add_right,dot_smul_right]
  -- Keep original absolute-value factors during substitution.
  rw [show η*a V=η*(σ*|a V|) from congrArg (fun q : ℝ => η*q) hp]
  linear_combination (η^2*|a V| * dot (gradient0 M) (gradient V M))*hσ

theorem exact_pair_amplitudes {η σ Q : ℝ} (hσ : σ^2=1)
    {M : Finset Site} {V W Z : State}
    (hW : W=update L eps η V) (hZ : Z=update L eps η W)
    (hV : live L (u V)=M) (hw : live L (u W)=M)
    (hp : a V=σ*|a V|) (hn : a W=-σ*|a W|) (hp2 : a Z=σ*|a Z|) :
    let κ := 2-Q
    let ell := η^2*size (gradient0 M)-2*κ
    let err := (curvature η V-Q)*|a V|+(curvature η W-Q)*|a W|+
      η^2*|a V| * (dot (gradient0 M) (gradient V M)-size (gradient0 M))
    |a Z| = (1+ell)*|a V|+κ*(|a V|-|a W|)+err := by
  have h0 : a W=(1-curvature η V)*a V+η*grad0 V := by rw [hW,secant_step]
  have h1 : a Z=(1-curvature η W)*a W+η*grad0 W := by rw [hZ,secant_step]
  have hpH := exact_oriented_hinge_step hσ hW hV hw hp
  have hr : |a Z|-(2-curvature η W)*(-|a W|)-(curvature η V-1)*|a V|=
      η*σ*(grad0 W-grad0 V) := by
    linear_combination σ*(h1-h0-hp2+(2-curvature η W)*hn+(curvature η V-1)*hp)-
      (|a Z|-(2-curvature η W)*(-|a W|)-(curvature η V-1)*|a V|)*hσ
  dsimp only
  linear_combination hr+hpH

theorem scalar_pair_readouts {η σ : ℝ} (hσ : σ^2=1) {V W : State}
    (hW : W=update L eps η V) (hp : a V=σ*|a V|) (hn : a W=-σ*|a W|) :
    |a V|-|a W| = (2-curvature η V)*|a V| + η*σ*grad0 V := by
  have h0 : a W=(1-curvature η V)*a V+η*grad0 V := by rw [hW,secant_step]
  linear_combination σ*(h0-hn+(1-curvature η V)*hp)-
      (|a V|-|a W|-(2-curvature η V)*|a V|)*hσ

#print axioms exact_pair_hidden
#print axioms exact_pair_amplitudes
#print axioms scalar_pair_readouts

end MAIS.CoinLine.Parity.SingleTail
