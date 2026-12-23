module

public import StructureCompetition.PencilSelection.FifthLimit

/-!
# A varying basis for the fifth square at every nonzero residue

ONE-DIRECTION-SHARED.md §4. Six extra pivots lie above all seventeen
pivot degrees of the fourth square. Only the limiting fifth member
must be monic of degree twenty-four.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {B : ℕ → Data} {A G : ℝ[X]} {p q : ℕ → ℝ[X]}

theorem AlongPrefix.quartic (h : AlongPrefix P B) :
    CoeffLimit (fun n => (B n).q) ((reference P).q) := by
  rw [reference_q]
  exact limit_tilted h.tau

theorem AlongPrefix.wideFit (h : AlongPrefix P B) (hh : P.h ≠ 0)
    (hp : CoeffLimit p A) (hm : A.Monic) (hd : A.natDegree = 24) :
    Fitted (fun n => (B n).wide (p n)) ((reference P).wide A) wideDegrees := by
  have h₀ := fitted_base ((h.square hh).congr (V := fun n => (B n).v*(B n).v)
    EventuallyEq.rfl (show P.V*P.V = (reference P).v*(reference P).v by rw [reference_v]))
  have hx : (A*X).natDegree = 25 := by rw [natDegree_mul_X,hd]; exact hm.ne_zero
  have hs : (A*X^2).natDegree = 26 := by rw [natDegree_mul_X_pow,hd]; exact hm.ne_zero
  have hq : (A*(reference P).q).natDegree = 28 := by
    rw [reference_q,natDegree_mul_X_pow,hd]
    exact hm.ne_zero
  have hH : (A*P.H).natDegree = 32 := by rw [hm.natDegree_mul (monic_H P),hd,degree_H]
  have ht : (A*P.T).natDegree = 36 := by rw [hm.natDegree_mul (monic_T P),hd,degree_T]
  have ha : (A*A).natDegree = 48 := by rw [hm.natDegree_mul hm,hd]
  have h₁ := h₀.step (hp.mul (limit_const X)) hx (by decide) (by decide)
  have h₂ := h₁.step (hp.mul (limit_const (X^2))) hs (by decide) (by decide)
  have h₃ := h₂.step (hp.mul h.quartic) hq (by decide) (by decide)
  have h₄ := h₃.step (hp.mul h.octic) hH (by decide) (by decide)
  have h₅ := h₄.step (hp.mul h.top) ht (by decide) (by decide)
  exact h₅.step (hp.mul hp) ha (by decide) (by decide)

theorem IsolatedPair.delete (h : IsolatedPair P A G) (hb : AlongPrefix P B)
    (hp : CoeffLimit p A) (hg : CoeffLimit q G) :
    ∃ π : ℕ → PolyEnd, (∀ᶠ n in atTop, Removes (B n) (p n) (π n)) ∧
      CoeffLimit (fun n => π n (q n)) G := by
  have hf := hb.wideFit h.residue hp h.standard.first h.standard.deg1
  obtain ⟨u,lu,hu,eu,tu⟩ := hf.fit [1,0,0,0,0,0] rfl
  obtain ⟨v,lv,hv,ev,tv⟩ := hf.fit [0,1,0,0,0,0] rfl
  obtain ⟨w,lw,hw,ew,tw⟩ := hf.fit [0,0,1,0,0,0] rfl
  obtain ⟨x,lx,hx,ex,tx⟩ := hf.fit [0,0,0,1,0,0] rfl
  obtain ⟨y,ly,hy,ey,ty⟩ := hf.fit [0,0,0,0,1,0] rfl
  obtain ⟨z,lz,hz,ez,tz⟩ := hf.fit [0,0,0,0,0,1] rfl
  refine ⟨fun n => deleteWide (B n) (p n) (u n) (v n) (w n) (x n) (y n) (z n),?_,?_⟩
  · filter_upwards [hu,hv,hw,hx,hy,hz] with n u₀ v₀ w₀ x₀ y₀ z₀
    exact removes_rows u₀ v₀ w₀ x₀ y₀ z₀
  have hG : G ∈ ((reference P).wide A).base := by
    change G ∈ (reference P).v*(reference P).v
    rw [reference_v]
    exact h.lower
  have hc₁ := hg.sub ((hp.mul hp).smul (tu hg))
  have hc₂ := hc₁.sub ((hp.mul hb.top).smul (tv hg))
  have hc₃ := hc₂.sub ((hp.mul hb.octic).smul (tw hg))
  have hc₄ := hc₃.sub ((hp.mul hb.quartic).smul (tx hg))
  have hc₅ := hc₄.sub ((hp.mul (limit_const (X^2))).smul (ty hg))
  have hc₆ := hc₅.sub ((hp.mul (limit_const X)).smul (tz hg))
  simp only [eu.1 _ hG,ev.1 _ hG,ew.1 _ hG,ex.1 _ hG,ey.1 _ hG,ez.1 _ hG,zero_smul,sub_zero] at hc₆
  exact hc₆

end
end StructureCompetition.PencilSelection
