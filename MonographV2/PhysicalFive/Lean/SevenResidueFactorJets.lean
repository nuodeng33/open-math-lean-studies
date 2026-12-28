import SevenResidueArmJets

/-! Recover both original factors from four evaluations in the mark variable. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Jet
open Radial (arm degreeAt)
open Polynomial Marks45
open scoped Polynomial
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

structure ChartTrack (Z : ℝ → Marks45.Chart) (z : Input Jet) : Prop where
  w : ∀ i, Tracks (fun t => (Z t).1 i) (z.1 i)
  l : ∀ i, Tracks (fun t => (Z t).2.1 i) (z.2.1 i)
  r : ∀ i, Tracks (fun t => (Z t).2.2.1 i) (z.2.2.1 i)
  s : Tracks (fun t => (Z t).2.2.2.1) z.2.2.2.1
  p : Tracks (fun t => (Z t).2.2.2.2) z.2.2.2.2

def sample (z : Marks45.Chart) (v : ℝ) (i : ℕ) := arm z.1 (interpolate z v) v i

def sampleJ (z : Input Jet) (v : Jet) (i : ℕ) :=
  fastArm z.1 (fun j => (z.2.1 j).add (v.mul (z.2.2.1 j))) v i

def quadRow (z : Marks45.Chart) (i : ℕ) :=
  (1/2)*(sample z 1 i+sample z (-1) i-2*sample z 0 i)

def cubicRow (z : Marks45.Chart) (i : ℕ) :=
  (1/6)*(sample z 2 i-3*sample z 1 i+3*sample z 0 i-sample z (-1) i)

def linearRow (z : Marks45.Chart) (i : ℕ) :=
  (1/2)*(sample z 1 i-sample z (-1) i)-cubicRow z i

theorem factor_rows (z : Marks45.Chart) (i : ℕ) :
    Radial.lo z i = sample z 0 i-z.2.2.2.2*quadRow z i-
      (z.2.2.2.1*z.2.2.2.2)*cubicRow z i ∧
    Radial.hi z i = linearRow z i+z.2.2.2.1*quadRow z i+
      (z.2.2.2.1^2-z.2.2.2.2)*cubicRow z i-z.1 8*Radial.lo z i := by
  have h (v : ℝ) : sample z v i = (P₀ X (X^12) z).coeff i+v*(P₁ X (X^12) z).coeff i+
      v^2*(P₂ X (X^12) z).coeff i+v^3*(P₃ X (X^12) z).coeff i := by
    rw [sample,← Radial.arm_eq,expansion]
    simp only [← map_pow,coeff_add,coeff_C_mul]
  unfold Radial.lo Radial.hi
  rw [F,G]
  simp only [linearRow,cubicRow,quadRow,h,coeff_sub,coeff_add,coeff_C_mul]
  constructor <;> ring

def j2 (z : Input Jet) (i : ℕ) :=
  half.mul (((sampleJ z (val 1) i).add (sampleJ z (val 1).neg i)).sub
    ((val 2).mul (sampleJ z (val 0) i)))

def j3 (z : Input Jet) (i : ℕ) :=
  (val 351).mul ((((sampleJ z (val 2) i).sub ((val 3).mul (sampleJ z (val 1) i))).add
    ((val 3).mul (sampleJ z (val 0) i))).sub (sampleJ z (val 1).neg i))

def j1 (z : Input Jet) (i : ℕ) :=
  (half.mul ((sampleJ z (val 1) i).sub (sampleJ z (val 1).neg i))).sub (j3 z i)

def lower (z : Input Jet) (i : ℕ) :=
  ((sampleJ z (val 0) i).sub (z.2.2.2.2.mul (j2 z i))).sub
    ((z.2.2.2.1.mul z.2.2.2.2).mul (j3 z i))

def upper (z : Input Jet) (i : ℕ) :=
  (((j1 z i).add (z.2.2.2.1.mul (j2 z i))).add
    (((z.2.2.2.1.mul z.2.2.2.1).sub z.2.2.2.2).mul (j3 z i))).sub
      ((z.1 8).mul (lower z i))

theorem ChartTrack.factors {Z : ℝ → Marks45.Chart} {z : Input Jet}
    (h : ChartTrack Z z) {i : ℕ} (hi : i < 48) (he : degreeAt i ≤ 24) :
    Tracks (fun t => Radial.lo (Z t) i) (lower z i) ∧
    Tracks (fun t => Radial.hi (Z t) i) (upper z i) := by
  have hs {v : ℝ} {a : Jet} (hv : Tracks (fun _ => v) a) :
      Tracks (fun t => sample (Z t) v i) (sampleJ z a i) :=
    tracks_arm (D:=fun t => interpolate (Z t) v) h.w
      (fun j => (h.l j).add (hv.mul (h.r j))) hv hi he
  have a := hs (Tracks.num 0)
  have b := hs (Tracks.num 1)
  have c := hs (Tracks.num 1).neg
  have d := hs (Tracks.num 2)
  have s : Tracks (fun _ => 1/6) (val 351) :=
    Tracks.const (positive_quotient 1 6 351 (by decide) (by decide))
  have A := half_tracks.mul ((b.add c).sub ((Tracks.num 2).mul a))
  have B := s.mul (((d.sub ((Tracks.num 3).mul b)).add ((Tracks.num 3).mul a)).sub c)
  have D := (half_tracks.mul (b.sub c)).sub B
  have g : Tracks (fun t => Radial.lo (Z t) i) (lower z i) := by
    rw [funext (fun t => (factor_rows (Z t) i).1)]
    exact (a.sub (h.p.mul A)).sub ((h.s.mul h.p).mul B)
  refine ⟨g,?_⟩
  rw [funext (fun t => (factor_rows (Z t) i).2)]
  exact ((D.add (h.s.mul A)).add ((h.s.sq.sub h.p).mul B)).sub ((h.w 8).mul g)

#print axioms factor_rows
#print axioms ChartTrack.factors
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Jet
