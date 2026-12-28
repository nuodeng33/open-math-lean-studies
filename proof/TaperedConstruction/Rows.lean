module

public import TaperedConstruction.Readout

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

namespace Rows

def length (p : Widths) : List Row → ℕ
  | [] => 0
  | u :: l => u.length p + length p l

def cost (k : ℕ) : List Row → ℕ
  | [] => 0
  | u :: l => u.cost k + cost k l + (3*k+1)

def image (p : Widths) (f g : ℕ → ℝ[X]) : List Row → ℝ[X]
  | [] => 0
  | u :: l => u.segment p f g + X^(u.length p) * image p f g l

/-- The unused tail is made available to earlier rows for high degree spill.
The first argument of Fits measures the number of chains already used. -/
inductive Fits (p : Widths) (s z : ℕ) : ℕ → List Row → Prop where
  | nil (a : ℕ) : Fits p s z a []
  | cons {u l} (h : u.Valid p s) (room : p.cap u.depth+p.cap u.depth ≤ length p l+z)
      (tail : Fits p s z (u.first+u.count) l) : Fits p s z u.first (u :: l)

variable {ι : Type*} {a k z s r : ℕ} {l : List Row} {p : Widths} {V W : Bank ι}
  {F G : ℕ → Formal ι} {d g : Request ι}

theorem carry_inc (hf : p.Carries s V F d) (inc : V ≤ W) : p.Carries s W F d :=
  fun i hi => ⟨(hf i hi).1.transport inc,(hf i hi).2⟩

theorem free_inc (hg : p.freeCarries s V G g) (inc : V ≤ W) : p.freeCarries s W G g :=
  fun i hi => ⟨(hg i hi).1.transport inc,(hg i hi).2⟩

theorem Fits.combine (h : Fits p s z a l) (hr : r ≤ 2^k)
    (hf : p.Carries s V F d) (hg : p.freeCarries s V G g) (base : Base V)
    (ready : p.Ready s V) (bound : length p l + z ≤ r) :
    ∃ W, Build r V (cost k l) W ∧ ∃ Q, Usable W (length p l+z) Q ∧ origin Q = 0 ∧
      ∀ j, variation j Q = image p (fun i => d i j) (fun i => g i j) l := by
  induction h generalizing V with
  | nil => exact ⟨V,.stay _,0,.zero,origin_zero,fun j => variation_zero j⟩
  | @cons u l hu gap tail ih =>
    rw [length] at bound ⊢
    obtain ⟨U,bu,P,hp,h₀,h₁⟩ := hu.readout base ready hf hg hr (by omega)
    obtain ⟨W,bw,Q,hq,h₂,h₃⟩ := ih (carry_inc hf bu.include) (free_inc hg bu.include)
      (base.transport bu.include) (ready.transport bu.include) (by omega)
    obtain ⟨Z,bz,hx⟩ := (base.transport (bu.include.trans bw.include)).power
      (show u.length p ≤ r by omega) hr
    have x : Usable Z (u.length p) (X^u.length p) := ⟨hx,(natDegree_X_pow _).le⟩
    obtain ⟨T,bt,ht⟩ := x.product (hq.transport bz.include) (r := r) (by omega)
    have hi := (hp.transport ((bw.include.trans bz.include).trans bt.include)).weaken
      (show u.length p+(p.cap u.depth+p.cap u.depth) ≤ u.length p + length p l + z by omega)
    refine ⟨T,.merge (bu.then_do bw) (bz.then_do bt) ?_,_,
      hi.add (ht.weaken (by omega)),?_,fun j => ?_⟩
    · rw [cost]
    · rw [origin_add,h₀,origin_mul,h₂,mul_zero,zero_add]
    · rw [variation_add,h₁,variation_mul,h₂,mul_zero,zero_add,h₃,image]
      simp [origin]

end Rows
end
end MultiplicationBudget.TaperedConstruction
