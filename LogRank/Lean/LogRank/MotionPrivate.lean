module

public import LogRank.MotionHereditary

/-! A choice of the shift on the column side costs a polynomial in the public protocol length and the rank bit-length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

def relabel (f : X → Q × G → Bool) (l : Y → X) (a : Z → Q) (i : Y) (v : Z × G) :=
  f (l i) (a v.1,v.2)

omit [Fintype G] in
theorem Vertical.relabel (hf : Vertical f c) (l : Y → X) (a : Z → Q) :
    Vertical (Motion.relabel f l a) c :=
  fun t => (hf t).pullInputs l (fun v : Z × G => (a v.1,v.2))

omit [Fintype G] in
theorem anchored.relabel (hf : anchored f) (l : Y → X) (a : Z → Q) :
    anchored (Motion.relabel f l a) :=
  fun x q => hf (l x) (a q)

variable [Fintype Q] [Fintype X]
def charge (l c : ℕ) := l*(stagesCost (l+1) c + (c+c+1) + l)+3

omit [Fintype X] in
theorem Vertical.all_blocks [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hf : Vertical f c) (h0 : anchored f) (hr : (bitMatrix f).rank ≤ r) :
    Every f (stagesCost (height r+1) c + (c+c+1)) := by
  intro U V _ _ l a A T ha ht
  let g := Motion.relabel f l (fun y => (a y).1)
  have hv : Vertical g c := hf.relabel _ _
  have he : anchored g := h0.relabel _ _
  have hr' : (bitMatrix g).rank ≤ r :=
    (rank_pullInputs f l (fun p : V × G => ((a p.1).1,p.2))).trans hr
  have hs : size g A (T ×ˢ univ) < 2^(height r+1) := by
    apply (ambient_size _ _ _).trans_lt
    rw [pow_succ]
    have := lt_two_height r
    omega
  exact (subset_hit hG hχ ha ht hv (by positivity) hs).block hG hv he (fun y => (a y).2)

theorem Vertical.protocol [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hf : Vertical f c) (h0 : anchored f) (hr : (bitMatrix f).rank ≤ r) :
    Computes f (charge (height r) c) :=
  (hf.all_blocks hG hχ h0 hr).protocol hr

open LogRankConjecture

theorem binary [Fintype Y] (g : X → Q × Spread.Word Y → Bool) (h0 : ∀ x q, g x (q,0) = false)
    (hc : ∀ t : Spread.Word Y,
      detCommComplexity (fun x v => g x v ^^ g x (v.1,t+v.2)) ≤ c) :
    detCommComplexity g ≤ charge (height (commMatrix g).rank) c := by
  have hv : Vertical g c := fun t => (computes_min _).weaken (hc t)
  exact (hv.protocol (Spread.binary_word Y) (binary_signs Y) h0
    (r := (bitMatrix g).rank) le_rfl).cost_le

end LogRank.Motion
