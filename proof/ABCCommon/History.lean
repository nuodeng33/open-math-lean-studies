module

public import ABCCommon.Forced
public import ABCCommon.Actual

/-! Exhaustion before closure for (20,12) and for the prescribed (24,8) branch. The old readout is retained. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

def Both (M D : ℝ[X]) (m n : ℕ) (r : ℕ) := ∃ b H V W Z,
    Tower V b H ∧ Grow 3 V ∧ Via V 8 4 W ∧ Via W m n Z ∧ M ∈ Z ∧ D ∈ W ∧
    (r = 8 → D ∈ V)

theorem Pair.twenty (h : Pair G D) (em : G.natDegree = 20) (ed : D.natDegree = 12) :
    Both G D 12 8 12 := by
  obtain ⟨Z,z,hG,hD⟩ := h
  cases z with
  | @step _ W x y run hx hy =>
    cases run with
    | @step _ V f g old hf hg =>
      have hv : Cap V 8 := old.cap
      have h16 : (f*g).natDegree ≤ 16 := hv.step hf hg _ (newRow _ _)
      obtain ⟨ht,hd,hi⟩ := twelve_first hv hG hD ed em h16
      obtain ⟨⟨v,hv',he⟩,last⟩ := via_twenty hv ht hx hy hi
      obtain ⟨b,H,t⟩ := three_tower old hv' (by omega)
      exact ⟨b,H,V,_,_,t,old,t.twelve hf hg ht,last,hG,hd,by simp⟩

theorem Pair12.twentyFour (h : Pair12 P D) (ed : D.natDegree = 8) :
    Both P D 12 12 8 := by
  obtain ⟨W,run,x,hx,y,hy,dx,dy,hP,hD⟩ := h
  have last := via hx hy dx dy (by decide) (by decide)
  have hd := last.cut run.cap (by decide) hD (by omega)
  cases run with
  | @step _ V f g old hf hg =>
    have hv : Cap V 8 := old.cap
    have dt := (full_deg hv hx (by omega)).trans dx
    have hd' := cut hv (by omega) hd (by omega)
    obtain ⟨b,H,t⟩ := three_tower old hd' (by omega)
    exact ⟨b,H,V,_,_,t,old,t.twelve hf hg dt,last,hP,hd,fun _ => hd'⟩

theorem Both.pair (h : Both M D m n k) : Pair M D := by
  obtain ⟨_,_,_,_,_,_,run,h4,h5,hM,hD,_⟩ := h
  exact ⟨_,h5.grow (h4.grow run),hM,h5.le hD⟩

theorem Both.pair12 (h : Both P D 12 12 8) : Pair12 P D := by
  obtain ⟨_,_,_,_,_,_,run,h4,h5,hP,hD,_⟩ := h
  obtain ⟨x,hx,y,hy,_,_,dx,dy,rfl⟩ := h5
  exact ⟨_,h4.grow run,x,hx,y,hy,dx,dy,hP,oldRow hD⟩

end
end MultiplicationBudget.ABCCommon
