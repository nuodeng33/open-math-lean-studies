module

public import LogRank.ArcGateMarks
public import LogRank.ArcGateDial

/-! The same reciprocal marks can be used for any smaller nested output projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

def wideJoined (r : ℝ) (G : Op Z d) (B : Bi Z d) (J : Op Z d)
    (t : ℝ) (f : Coef Z d) (s h : ℕ) (y : Tape (Key Z d) h)
    (g : Option (Key Z d) → ℂ) :=
  applyC (wideStack (tuned B G J t) h)
    (ct (fun p => strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p g)
        (fun p => strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p g)) y

theorem wideJoined_form (r : ℝ) (G : Op Z d) (B : Bi Z d) (J : Op Z d)
    (t : ℝ) (f : Coef Z d) (s h : ℕ) (y : Tape (Key Z d) h) :
    Form (s+s) (wideJoined r G B J t f s h y) :=
  Form.act (X := fun (p : PairTape (Branch Z d) h h) g =>
      strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p.1 g *
      strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p.2 g)
    (fun p => Form.mul ⟨liftT r (bent B * G) (cuts (bundle Z d * dial G J t⁻¹) f h p.1) s,rfl⟩
      ⟨liftT r (bent B * G) (cuts (bundle Z d * dial G J t⁻¹) f h p.2) s,rfl⟩)
    (wideStack (tuned B G J t) h) y

namespace GateProof

theorem projected {t : ℝ} (hg : Gᵀ = G) (hgg : G*G = G) (hj : Jᵀ = J)
    (hpg : P*G = G) (hgj : G*J = G) (hpj : P*J = P) (ht : 0 < t)
    (r : ℝ) (B : Bi Z d) (f : Coef Z d) (s h : ℕ) (y : Tape (Key Z d) h)
    (g : Option (Key Z d) → ℂ) :
    applyC (wideStack (tuned B G P t) h)
      (ct (fun p => strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p g)
          (fun p => strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p g)) y =
    applyC (wideStack (gate B G * kronecker (joint P) (joint P)) h)
      (ct (fun p => strokes r (bundle Z d) (bent B * G) f s h p g)
          (fun p => strokes r (bundle Z d) (bent B * G) f s h p g)) y := by
  rw [strokes_move,wideStack_pair,dial_sym hg hj,tuned,Matrix.mul_assoc,kron_comp,
    dial_cancel hgg hgj hpg hpj ht]

end GateProof

theorem wideJoined_move {t : ℝ} (hg : Gᵀ = G) (hgg : G*G = G)
    (hp : Pᵀ = P) (hpp : P*P = P) (hj : Jᵀ = J) (hpg : P*G = G)
    (hgp : G*P = G) (hgj : G*J = G) (hpj : P*J = P) (ht : 0 < t)
    (r : ℝ) (B : Bi Z d) (f : Coef Z d) (s h : ℕ) (y : Tape (Key Z d) h)
    (g : Option (Key Z d) → ℂ) :
    wideJoined r G B P t f s h y g =
    applyC (wideStack (tuned B G P t) h)
      (ct (fun p => strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p g)
          (fun p => strokes r (bundle Z d * dial G J t⁻¹) (bent B * G) f s h p g)) y := by
  rw [wideJoined,GateProof.projected hg hgg hp hpg hgp hpp ht,
    GateProof.projected hg hgg hj hpg hgj hpj ht]

end LogRank.Square.Fast.Arc
