module

public import MAISO6Model
public import MAISO6Average

@[expose] public section

/-! The only rank-one obstructions to the inverse-moment estimate are
coordinate axes. No spectral simplicity or unproved diagonalization. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
variable {p : ℕ}

abbrev Cell (p : ℕ) := Fin p × Fin p
abbrev Feature (p : ℕ) := Cell p → ℝ
abbrev InputPair (p : ℕ) := Lookup p × Lookup p
def pre (u : InputPair p) (i : Cell p) := u.1 i.1 + u.2 i.2
def square (u : InputPair p) : Feature p := fun i => pre u i ^ 2
def pairing (e z : Feature p) := ∑ i, e i * z i
def B (e : Feature p) (u v : InputPair p) := ∑ i, e i * (pre u i * pre v i)
def Q (e : Feature p) (u : InputPair p) := B e u u

theorem Q_eq (e : Feature p) (u : InputPair p) : Q e u = pairing e (square u) := by
  simp [Q,B,pairing,square,sq]

theorem expand_Q (e : Feature p) (u v h : InputPair p) (x y : ℝ) :
    Q e (h + y • v + x • u) =
      plane (Q e u) (B e u v) (Q e v) (B e u h) (B e v h) (Q e h) x y := by
  simp only [Q,B,plane,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [pre]
  ring

theorem flip_B (e : Feature p) (u v : InputPair p) : B e u v = B e v u := by
  simp only [B,mul_comm (pre u _)]

theorem add_B (e : Feature p) (u v h : InputPair p) :
    B e (u+v) h = B e u h + B e v h := by
  rw [B,B,B,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [pre]
  ring

def lhs (i : Fin p) : InputPair p := (fun k => if k=i then 1 else 0,0)
def rhs (j : Fin p) : InputPair p := (0,fun k => if k=j then 1 else 0)

theorem cross_B (e : Feature p) (i j : Fin p) : B e (lhs i) (rhs j) = e (i,j) := by
  simp [B,Fintype.sum_prod_type,pre,lhs,rhs,mul_ite]

theorem left_B (e : Feature p) {i j : Fin p} (h : i ≠ j) : B e (lhs i) (lhs j) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.1 = i
  · simp [pre,lhs,hk,h]
  · simp [pre,lhs,hk]

theorem right_B (e : Feature p) {i j : Fin p} (h : i ≠ j) : B e (rhs i) (rhs j) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.2 = i
  · simp [pre,rhs,hk,h]
  · simp [pre,rhs,hk]

def planeGood (e : Feature p) (u v : InputPair p) :=
  Q e u ≠ 0 ∧ (B e u v)^2 - Q e u * Q e v ≠ 0

private theorem diag_ne {e : Feature p} (h : ¬ ∃ u v, planeGood e u v)
    {u v : InputPair p} (hB : B e u v ≠ 0) : Q e u ≠ 0 := by
  intro hu
  have hh (w : InputPair p) (hw : Q e w ≠ 0) : B e w u = 0 := by
    by_contra hh
    exact h ⟨w,u,hw,by simpa [hu] using pow_ne_zero 2 hh⟩
  have hv : Q e v = 0 := by
    by_contra hv
    exact hB ((flip_B _ _ _).trans (hh v hv))
  have hq : Q e (u+v) ≠ 0 := by
    unfold Q at *
    rw [add_B,flip_B e u _,flip_B e v (u+v),add_B,add_B,flip_B e v u,hu,hv]
    exact by simpa using hB
  have h' := hh (u+v) hq
  rw [add_B,flip_B e v u,show B e u u = 0 from hu,zero_add] at h'
  exact hB h'

theorem off_axis {e : Feature p} {a b : Cell p} (ha : e a ≠ 0) (hb : e b ≠ 0) (hne : a ≠ b) :
    ∃ u v, planeGood e u v := by
  by_contra h
  have hc (i : Cell p) (hi : e i ≠ 0) : B e (lhs i.1) (rhs i.2) ≠ 0 := by rwa [cross_B]
  by_cases he : a.1=b.1
  · have hv : a.2 ≠ b.2 := fun hs => hne (Prod.ext he hs)
    have hl := diag_ne h ((flip_B e _ _).trans_ne (hc a ha))
    have hr := diag_ne h ((flip_B e _ _).trans_ne (hc b hb))
    exact h ⟨_,rhs b.2,hl,by rw [right_B e hv];simp [hl,hr]⟩
  · have hl := diag_ne h (hc a ha)
    have hr := diag_ne h (hc b hb)
    exact h ⟨_,lhs b.1,hl,by rw [left_B e he];simp [hl,hr]⟩

#print axioms off_axis
end
end MAIS.O6
