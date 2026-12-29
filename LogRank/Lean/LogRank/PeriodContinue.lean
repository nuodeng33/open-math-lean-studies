module

public import LogRank.PeriodDescent
public import LogRank.Strips

/-! Exact postprocessing and sequential composition for binary protocols. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open LogRankConjecture
variable {f g : X → Y → Bool} {c d e : ℕ}

theorem after_protocol (P : Protocol X Y) (F : Bool → X → Y → Bool)
    (hF : ∀ b, Computes (F b) d) :
    Computes (fun x y => F (P.eval x y) x y) (P.depth+d) := by
  induction P with
  | leaf b => simpa only [Protocol.eval,Protocol.depth,zero_add] using hF b
  | sendLeft p next ih =>
    choose Q he hd using ih
    refine ⟨.sendLeft p Q,?_,?_⟩
    · funext x y
      rw [Protocol.eval,he,Protocol.eval]
    simp only [Protocol.depth]
    have := hd false
    have := hd true
    omega
  | sendRight p next ih =>
    choose Q he hd using ih
    refine ⟨.sendRight p Q,?_,?_⟩
    · funext x y
      rw [Protocol.eval,he,Protocol.eval]
    simp only [Protocol.depth]
    have := hd false
    have := hd true
    omega

theorem post (hf : Computes f c) (b : Bool) : Computes (fun x y => f x y ^^ b) c := by
  obtain ⟨P,rfl,hp⟩ := hf
  exact (after_protocol P (fun a _ _ => a ^^ b) (d := 0)
    (fun a => ⟨.leaf (a ^^ b),rfl,le_rfl⟩)).weaken hp

theorem difference (hf : Computes f c) (hg : Computes g d) :
    Computes (fun x y => f x y ^^ g x y) (c+d) := by
  obtain ⟨P,rfl,hp⟩ := hf
  have hu (a : Bool) : Computes (fun x y => a ^^ g x y) d := by
    simpa only [Bool.xor_comm a] using post hg a
  exact (after_protocol P (fun a x y => a ^^ g x y) hu).weaken (Nat.add_le_add_right hp _)

theorem public_change (hf : Computes f c) (g : Y → Y) :
    Computes (Translates.change g f) (c+c) :=
  difference hf (hf.pullInputs id g)

end LogRank.Periods
