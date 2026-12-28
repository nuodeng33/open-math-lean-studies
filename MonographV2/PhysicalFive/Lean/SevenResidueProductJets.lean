import SevenResidueFactorJets

/-! Full convolution and readout of the original 39 entries and the physical shape. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Jet
open Marks45 Radial
noncomputable section
set_option maxRecDepth 6800
set_option maxHeartbeats 1600000

def jTrim (b : ℕ) (f : ℕ → Jet) (i : ℕ) := if degreeAt i ≤ b then f i else val 0

def prod (z : Input Jet) (n : ℕ) :=
  Jet.sum (fun i => (jTrim 24 (upper z) i).mul (jTrim 20 (lower z) (n-i))) (n+1)

def ind (i j : ℕ) := if i = j then val 1 else val 0

def hj (w : Fin 11 → Jet) (i : ℕ) :=
  ((((val 1).mul (ind i 2)).add ((w 0).mul (ind i 13))).add
    ((w 3).mul (ind i 25))).add ((w 6).mul (ind i 36))

def tj (w : Fin 11 → Jet) (i : ℕ) :=
  let g := (((w 6).add ((w 3).mul (w 1))).add ((w 0).mul (w 4))).sub
    (((val 2).mul (w 0)).mul (w 3))
  (((((((val 1).mul (ind i 3)).add ((w 1).mul (ind i 14))).add
    ((w 2).mul (ind i 13))).add ((w 4).mul (ind i 26))).add
    ((w 5).mul (ind i 25))).add (g.mul (ind i 37))).add ((w 7).mul (ind i 36))

def modelJ (z : Input Jet) (i : Fin 39) :=
  let n := address (Physical45.slot i)
  (prod z n).add (((z.1 9).mul (tj z.1 n)).add ((z.1 10).mul (hj z.1 n)))

def shapeJ (z : Input Jet) (i : Fin 4) := lower z (4-i.val)

theorem track_indicator (i j : ℕ) : Tracks (fun _ => if i = j then 1 else 0) (ind i j) := by
  unfold ind
  split <;> first | exact Tracks.num 0 | exact Tracks.num 1

theorem track_sum (a : ℕ → ℝ → ℝ) (A : ℕ → Jet) (m : ℕ)
    (h : ∀ i < m, Tracks (a i) (A i)) :
    Tracks (fun t => ∑ i ∈ Finset.range m, a i t) (Jet.sum A m) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Tracks.num 0
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h m (by omega))

namespace ChartTrack
variable {Z : ℝ → Marks45.Chart} {z : Input Jet}

theorem trackH (h : ChartTrack Z z) (n : ℕ) :
    Tracks (fun t => rowH (Z t).1 n) (hj z.1 n) :=
  ((((Tracks.num 1).mul (track_indicator n 2)).add ((h.w 0).mul (track_indicator n 13))).add
    ((h.w 3).mul (track_indicator n 25))).add ((h.w 6).mul (track_indicator n 36))

theorem trackT (h : ChartTrack Z z) (n : ℕ) :
    Tracks (fun t => rowT (Z t).1 n) (tj z.1 n) := by
  have g := (((h.w 6).add ((h.w 3).mul (h.w 1))).add ((h.w 0).mul (h.w 4))).sub
    (((Tracks.num 2).mul (h.w 0)).mul (h.w 3))
  exact (((((((Tracks.num 1).mul (track_indicator n 3)).add ((h.w 1).mul (track_indicator n 14))).add
    ((h.w 2).mul (track_indicator n 13))).add ((h.w 4).mul (track_indicator n 26))).add
    ((h.w 5).mul (track_indicator n 25))).add (g.mul (track_indicator n 37))).add
      ((h.w 7).mul (track_indicator n 36))

theorem output (h : ChartTrack Z z) (n : ℕ) (hn : n < 48) :
    Tracks (fun t => convolution (Radial.hi (Z t)) (Radial.lo (Z t)) n) (prod z n) := by
  let f i t := trim 24 (Radial.hi (Z t)) i
  let g j t := trim 20 (Radial.lo (Z t)) j
  apply track_sum (fun i t => f i t * g (n-i) t) _ (n+1)
  intro i hi
  have a : Tracks (f i) (jTrim 24 (upper z) i) := by
    unfold f trim jTrim
    split
    · exact (h.factors (i:=i) (by omega) (by assumption)).2
    exact Tracks.num 0
  have b : Tracks (g (n-i)) (jTrim 20 (lower z) (n-i)) := by
    unfold g trim jTrim
    split
    · exact (h.factors (i:=n-i) (by omega) (by omega)).1
    exact Tracks.num 0
  exact a.mul b

theorem model (h : ChartTrack Z z) (i : Fin 39) :
    Tracks (fun t => Marks45.model 0 (Z t) i) (modelJ z i) := by
  simp only [packed_model,target_eq]
  have ha : address (Physical45.slot i) < 48 := by
    obtain ⟨_,hb,_⟩ := slot_bounds i
    unfold address
    omega
  exact (h.output _ ha).add (((h.w 9).mul (h.trackT _)).add ((h.w 10).mul (h.trackH _)))

theorem shape (h : ChartTrack Z z) (i : Fin 4) :
    Tracks (fun t => Marks45.shape 0 (Z t) i) (shapeJ z i) := by
  simp only [packed_shape]
  exact (h.factors (i:=4-i.val) (by omega) (by unfold degreeAt; omega)).1

#print axioms model
#print axioms shape
end ChartTrack
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Jet
