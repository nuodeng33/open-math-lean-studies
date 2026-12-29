module

public import LogRank.MotionBound

/-! The derivative argument allows one rank drop, a fixed comparison, or a common orbit restriction. -/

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

omit [AddCommGroup G] in
theorem Hit.mono (h : Hit f A T d) (he : d ≤ e) : Hit f A T e := by
  obtain ⟨R,hr,E,a,hx,hy,ht,hc⟩ := h
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) he
  exact ⟨R,hr,E,a,hx.trans (Nat.mul_le_mul_right _ h),hy.trans (Nat.mul_le_mul_right _ h),ht,hc⟩

theorem alternate [Nonempty I] [Fintype Q] (hG : Spread.Binary G) (hχ : Signs χ)
    (hw : Bundle W T b) (ht : T.Nonempty) (ha : A.Nonempty)
    (hf : Vertical f c) (hr : size f A W < 2^L) (hp : 0 < L) (hb : b ≤ steps L c) :
    Hit f A T (terminal (cap L c)) ∨ Drop f A W (tests L c) ∨
      GainOn W T (indexBound (cap L c)) (cap L c + listBound (cap L c)) := by
  by_cases hn : Drop f A W (tests L c)
  · exact Or.inr (Or.inl hn)
  have hl := positive_size f ha (hw.live ht)
  obtain ⟨a,hv,hv'⟩ := faithful (f := f) (A := A) (B := W) rfl
  obtain ⟨S,hs,hm,hc⟩ := prepare (v := coords f a) hl hr
    (fun y _ i => column_unit f A y (a i)) hv (power (c+1))
  rcases hc with hlow|⟨M,hu,hthin⟩
  · have := hv' S hs
    exact (hn ⟨A,Subset.rfl,S,hs,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),hm,by omega⟩).elim
  have hL := (Nat.mul_le_mul_left (2*size f A W) (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_succ c))).trans (loss_bound hp hr _)
  obtain ⟨F,v,hD⟩ := detect hG hf ha hn hL (nonempty_of_mass (hw.live ht) hm) hs a M hu hthin
  rcases resolve (d := tests L c) hw (nonempty_of_mass (hw.live ht) hm) hs hm hD with h|h
  · have := (cap_room hb).1
    exact Or.inl (h.mono (by unfold terminal;omega))
  obtain ⟨U,hu,hu',he⟩ := h
  exact Or.inr (Or.inr (raise_price hG hχ hw ht hD hu hs hu' he hr hl hb))

end LogRank.Motion
