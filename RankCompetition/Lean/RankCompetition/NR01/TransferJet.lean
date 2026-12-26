module

public import RankCompetition.NR01.Model
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Weighted directional derivatives on the open upper half-plane. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
namespace RankCompetition.NR01.Transfer

open scoped ContDiff

abbrev Pt := ℝ × ℝ
abbrev Field := Pt → ℝ

def Dx (f : Field) (z : Pt) := z.2 * fderiv ℝ f z (1,0)
def Dt (f : Field) (z : Pt) := z.2 * fderiv ℝ f z (0,1)

structure Jet (f : Field) (z : Pt) (a b : ℝ) : Prop where
  reg : DifferentiableAt ℝ f z
  dx : Dx f z = a
  dt : Dt f z = b

variable {z : Pt} {f g : Field} {a b c d : ℝ}

lemma selfJet (h : DifferentiableAt ℝ f z) : Jet f z (Dx f z) (Dt f z) := ⟨h,rfl,rfl⟩

lemma Jet.adjust (h : Jet f z a b) (ha : a = c) (hb : b = d) : Jet f z c d := by
  rw [← ha, ← hb]
  exact h

lemma Jet.const (z : Pt) (a : ℝ) : Jet (fun _ => a) z 0 0 := by
  refine ⟨differentiableAt_const _, ?_, ?_⟩ <;>
    simp [Dx, Dt, fderiv_const_apply]

lemma Jet.first (z : Pt) : Jet Prod.fst z z.2 0 := by
  refine ⟨differentiableAt_fst, ?_, ?_⟩ <;> simp [Dx, Dt, fderiv_fst]

lemma Jet.second (z : Pt) : Jet Prod.snd z 0 z.2 := by
  refine ⟨differentiableAt_snd, ?_, ?_⟩ <;> simp [Dx, Dt, fderiv_snd]

lemma Jet.add (h : Jet f z a b) (k : Jet g z c d) :
    Jet (fun p => f p + g p) z (a+c) (b+d) := by
  refine ⟨h.reg.add k.reg, ?_, ?_⟩
  · rw [← h.dx, ← k.dx]
    unfold Dx
    rw [fderiv_fun_add h.reg k.reg]
    simp [mul_add]
  · rw [← h.dt, ← k.dt]
    unfold Dt
    rw [fderiv_fun_add h.reg k.reg]
    simp [mul_add]

lemma Jet.sub (h : Jet f z a b) (k : Jet g z c d) :
    Jet (fun p => f p - g p) z (a-c) (b-d) := by
  refine ⟨h.reg.sub k.reg, ?_, ?_⟩
  · rw [← h.dx, ← k.dx]
    unfold Dx
    rw [fderiv_fun_sub h.reg k.reg]
    simp [mul_sub]
  · rw [← h.dt, ← k.dt]
    unfold Dt
    rw [fderiv_fun_sub h.reg k.reg]
    simp [mul_sub]

lemma Jet.mul (h : Jet f z a b) (k : Jet g z c d) :
    Jet (fun p => f p * g p) z (a*g z+f z*c) (b*g z+f z*d) := by
  refine ⟨h.reg.mul k.reg, ?_, ?_⟩
  · rw [← h.dx, ← k.dx]
    unfold Dx
    rw [fderiv_fun_mul h.reg k.reg]
    simp
    ring
  · rw [← h.dt, ← k.dt]
    unfold Dt
    rw [fderiv_fun_mul h.reg k.reg]
    simp
    ring

lemma Jet.comp {φ : ℝ → ℝ} {v : ℝ} (h : Jet f z a b)
    (k : HasDerivAt φ v (f z)) : Jet (fun p => φ (f p)) z (v*a) (v*b) := by
  have hk := k.comp_hasFDerivAt z h.reg.hasFDerivAt
  change Jet (φ ∘ f) z _ _
  refine ⟨hk.differentiableAt, ?_, ?_⟩
  · rw [← h.dx]
    unfold Dx
    rw [hk.fderiv]
    simp
    ring
  · rw [← h.dt]
    unfold Dt
    rw [hk.fderiv]
    simp
    ring

lemma Jet.scale (h : Jet f z a b) (k : ℝ) :
    Jet (fun p => k*f p) z (k*a) (k*b) := by
  simpa using (Jet.const z k).mul h

lemma Jet.sq (h : Jet f z a b) :
    Jet (fun p => (f p)^2) z (2*f z*a) (2*f z*b) := by
  simpa only [_root_.sq, two_mul, add_mul, mul_comm a, mul_comm b] using h.mul h

lemma Jet.div (h : Jet f z a b) (k : Jet g z c d) (hg : g z ≠ 0) :
    Jet (fun p => f p / g p) z
      ((a*g z-f z*c)/g z^2) ((b*g z-f z*d)/g z^2) := by
  have hi := k.comp ((hasDerivAt_id' (g z)).inv hg)
  simp only [Pi.inv_apply] at hi
  simp only [div_eq_mul_inv]
  apply (h.mul hi).adjust <;> field_simp <;> ring

lemma Jet.sum {ι : Type*} {F : ι → Field} {A B : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Jet (F i) z (A i) (B i)) :
    Jet (fun p => ∑ i ∈ S, F i p) z (∑ i ∈ S, A i) (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Jet.const z 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

def Smooth (f : Field) (z : Pt) := ContDiffAt ℝ ∞ f z
def Once (f : Field) (z : Pt) := ContDiffAt ℝ 1 f z

lemma Smooth.diff (h : Smooth f z) : DifferentiableAt ℝ f z :=
  h.differentiableAt (by simp)

lemma Smooth.once (h : Smooth f z) : Once f z :=
  h.of_le (by simp)

lemma Once.diff (h : Once f z) : DifferentiableAt ℝ f z :=
  h.differentiableAt one_ne_zero

lemma Smooth.dx (h : Smooth f z) : Smooth (Dx f) z := by
  exact (contDiffAt_snd).mul ((h.fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma Smooth.dt (h : Smooth f z) : Smooth (Dt f) z := by
  exact (contDiffAt_snd).mul ((h.fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma smooth_comm (h : Smooth f z) :
    Dt (Dx f) z - Dx (Dt f) z = Dx f z := by
  have h' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hsym := h.isSymmSndFDerivAt (by simp) (1,0) (0,1)
  have h₁ := (Jet.second z).mul (selfJet (h'.clm_apply (differentiableAt_const (1,0))))
  have h₂ := (Jet.second z).mul (selfJet (h'.clm_apply (differentiableAt_const (0,1))))
  change Dt (fun p => p.2 * fderiv ℝ f p (1,0)) z -
    Dx (fun p => p.2 * fderiv ℝ f p (0,1)) z = _
  rw [h₁.dt, h₂.dx]
  unfold Dt Dx
  simp [fderiv_clm_apply h' (differentiableAt_const _), fderiv_const_apply]
  rw [hsym]
  ring

end RankCompetition.NR01.Transfer
