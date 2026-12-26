module

public import TaperedConstruction.Directions

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

namespace Rows
variable {p : Widths} {s a z k r : ℕ} {l : List Row}

theorem Fits.direction (h : Fits p s z a l) (hk : k < length p l) :
    ∃ f g, Test p s a f g ∧ Starts (image p f g l) k := by
  induction h generalizing k with
  | nil => rw [length] at hk; omega
  | @cons u l h gap tail ih =>
    rw [length] at hk
    rcases lt_or_ge k (u.length p) with lt|le
    · obtain ⟨f,g,hfg,hd⟩ := h.direction lt
      exact ⟨f,g,hfg,by rw [image]; exact hd.add_high _ lt⟩
    obtain ⟨f,g,hfg,hd⟩ := ih (k := k-u.length p) (by omega)
    refine ⟨f,g,⟨fun i hi => hfg.prior i (by omega),hfg.actual,hfg.free⟩,?_⟩
    rw [image,Row.prior_zero hfg,zero_add]
    simpa only [Nat.add_sub_of_le le] using hd.shift (u.length p)

theorem image_zero (p : Widths) (l : List Row) : image p (fun _ => 0) (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [image,Row.segment,block,ih]

structure Centered (p : Widths) (l : List Row) (r : ℕ) (P : Formal (Fin (r+1))) : Prop where
  zero : origin P = 0
  low : ∀ j, j.val < length p l → Starts (variation j P) j.val
  high : ∀ j, length p l ≤ j.val → variation j P = 0

theorem Fits.choose_all (h : Fits p s z a l) (r : ℕ) :
    ∃ d g : Request (Fin (r+1)), p.Allowed s d ∧ p.freeAllowed s g ∧
      ∀ j : Fin (r+1), let Q := image p (fun i => d i j) (fun i => g i j) l
          (j.val < length p l → Starts Q j.val) ∧ (length p l ≤ j.val → Q = 0) := by
  have choices (j : Fin (r+1)) :
      ∃ f g, Test p s a f g ∧ (j.val < length p l → Starts (image p f g l) j.val) ∧
        (length p l ≤ j.val → image p f g l = 0) := by
    by_cases hj : j.val < length p l
    · obtain ⟨f,g,ht,hs⟩ := h.direction hj
      exact ⟨f,g,ht,fun _ => hs,fun h' => (hj.not_ge h').elim⟩
    exact ⟨fun _ => 0,fun _ => 0,⟨fun _ _ => ⟨rfl,rfl⟩,
      fun _ _ => Submodule.zero_mem _,fun _ _ => Submodule.zero_mem _⟩,
      fun h' => (hj h').elim,fun _ => image_zero _ _⟩
  choose f g ht hd using choices
  exact ⟨fun i j => f j i,fun i j => g j i,fun i hi j => (ht j).actual i hi,
    fun i hi j => (ht j).free i hi,hd⟩

theorem Fits.realize (h : Fits p s z a l) (hr : r ≤ 2^k)
    (hc : p.cap s ≤ r) (bound : length p l + z ≤ r) :
    ∃ W, Build r (start _) (p.N s + s*(15*k+1) + cost k l) W ∧
      (∀ i ≤ p.w 0, X^i ∈ W) ∧
      ∃ P : Formal (Fin (r+1)), Usable W r P ∧ Centered p l r P := by
  obtain ⟨d,g,hd,hg,spec⟩ := h.choose_all r
  obtain ⟨V,bv,hp,ready,F,G,hf,hG⟩ := Widths.produce hr hc hd hg
  obtain ⟨W,bw,Q,hq,h₀,h₁⟩ := h.combine hr hf hG (Base.start.transport bv.include) ready bound
  refine ⟨W,bv.then_do bw,fun i hi => bw.include (hp i hi),Q,hq.weaken bound,h₀,
    fun j hj => ?_,fun j hj => ?_⟩
  · rw [h₁]
    exact (spec j).1 hj
  · rw [h₁]
    exact (spec j).2 hj

end Rows
end
end MultiplicationBudget.TaperedConstruction
