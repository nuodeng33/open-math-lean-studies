module

public import StructureCompetition.PencilSelection.MovingOrigin

/-!
# Three triangular tables over a variable prefix

ONE-DIRECTION-SHARED.md §§1–2. Store the low, middle and high products
on L and the shifted quadratic axis. Only the limiting degrees are used
to certify independence of the moving columns.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Data.lowTable (D : Data) (P : Prefix) (V : Reg) : Table :=
  ⟨V,[D.fourth P*D.axis,D.fourth P*X,X^3]⟩

def Data.midTable (D : Data) (P : Prefix) : Table :=
  ⟨D.v,[D.h*D.h,D.h*D.axis,D.h*X,D.fourth P*D.axis,D.fourth P*X,X^3]⟩

def Data.headTable (D : Data) (P : Prefix) : Table :=
  ((((D.midTable P).push (D.t*X)).push (D.t*D.axis)).push (D.t*D.h)).push (D.t*D.t)

def Data.allTable (D : Data) (P : Prefix) : Table := (D.headTable P).push (D.t*D.fourth P)

variable {P : Prefix} {B : ℕ → Data} {V : ℕ → Reg} {W : Reg} {ds : List ℕ}

theorem AlongPrefix.axis (h : AlongPrefix P B) :
    CoeffLimit (fun n => (B n).axis) (reference P).axis := by
  rw [reference_axis]
  have ht := (limit_const X).C_mul (h.tau.div_const 2)
  rw [zero_div,map_zero,zero_mul] at ht
  simpa only [Data.axis,add_zero] using (limit_const (X^2)).add ht

theorem AlongPrefix.line (h : AlongPrefix P B) :
    CoeffLimit (fun n => (B n).fourth P) ((reference P).fourth P) := by
  rw [reference_fourth]
  exact (limit_tilted h.tau).add (limit_const _)

theorem AlongPrefix.track_u (h : AlongPrefix P B) :
    Tracked (fun n => (B n).u) (reference P).u [8,4,2,1,0] := by
  have he : Tracked (fun n => (B n).e) (reference P).e [4,2,1,0] := by
    rw [reference_e]
    exact tracked_first.step (limit_tilted h.tau) (natDegree_X_pow _) (by decide) (by decide)
  exact he.step h.octic (degree_H P) (by decide) (by decide)

theorem AlongPrefix.track_v (h : AlongPrefix P B) :
    Tracked (fun n => (B n).v) (reference P).v [12,8,4,2,1,0] :=
  h.track_u.step h.top (degree_T P) (by decide) (by decide)

theorem AlongPrefix.fit_low (h : AlongPrefix P B) (ht : Tracked V W ds)
    (h₃ : 3 ∉ ds) (h₅ : 5 ∉ ds) (h₆ : 6 ∉ ds) :
    Fitted (fun n => (B n).lowTable P (V n)) ((reference P).lowTable P W) (6::5::3::ds) := by
  have h₁ := (fitted_base ht).step (limit_const (X^3)) (natDegree_X_pow 3) (by decide) h₃
  have ha : ((reference P).fourth P*X).natDegree = 5 := by
    rw [reference_fourth,natDegree_mul_X,degree_L]
    exact (monic_L P).ne_zero
  have hb : ((reference P).fourth P*(reference P).axis).natDegree = 6 := by
    rw [reference_fourth,reference_axis,natDegree_mul_X_pow,degree_L]
    exact (monic_L P).ne_zero
  have h₂ := h₁.step (h.line.mul (limit_const X)) ha (by decide) (by simp [h₅])
  exact h₂.step (h.line.mul h.axis) hb (by decide) (by simp [h₆])

theorem AlongPrefix.fit_mid (h : AlongPrefix P B) :
    Fitted (fun n => (B n).midTable P) ((reference P).midTable P)
      [16,10,9,6,5,3,12,8,4,2,1,0] := by
  have ht := h.fit_low h.track_v (by decide) (by decide) (by decide)
  have h₁ : (P.H*X).natDegree = 9 := by
    rw [natDegree_mul_X,degree_H];exact (monic_H P).ne_zero
  have h₂ : (P.H*(reference P).axis).natDegree = 10 := by
    rw [reference_axis,natDegree_mul_X_pow,degree_H];exact (monic_H P).ne_zero
  have h₃ : (P.H*P.H).natDegree = 16 := by
    rw [(monic_H P).natDegree_mul (monic_H P),degree_H]
  have hi := ht.step (h.octic.mul (limit_const X)) h₁ (by decide) (by decide)
  have hj := hi.step (h.octic.mul h.axis) h₂ (by decide) (by decide)
  exact hj.step (h.octic.mul h.octic) h₃ (by decide) (by decide)

end
end StructureCompetition.PencilSelection
