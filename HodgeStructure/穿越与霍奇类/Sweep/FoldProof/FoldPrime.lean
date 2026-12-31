import Mathlib.GroupTheory.PGroup

/-!
Regular powers in prime characteristic.  Summing is done by values,
so no orbit representatives or choices of bases in cohomology enter.
-/
namespace FoldPrime
open MulAction

variable {p : ℕ} [Fact p.Prime] {G A I : Type*} [Group G]

theorem fixedFiber [Fintype A] [MulAction G A] (gp : IsPGroup p G)
    (f : A → ZMod p) (inv : ∀ g : G, ∀ x, f (g • x) = f x) (v : ZMod p) :
    Nat.card {x // f x = v} ≡
        Nat.card {x : fixedPoints G A // f x.val = v} [MOD p] := by
  let : MulAction G {x // f x = v} := {
    smul := fun g x => ⟨g • x.val, (inv g _).trans x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun a b x => Subtype.ext (mul_smul a b x.val) }
  let e : fixedPoints G {x // f x = v} ≃ {x : fixedPoints G A // f x.val = v} := {
    toFun := fun x => ⟨⟨x.val.val,mem_fixedPoints.mpr fun g =>
      congrArg Subtype.val (mem_fixedPoints.mp x.property g)⟩,x.val.property⟩
    invFun := fun x => ⟨⟨x.val.val,x.property⟩,mem_fixedPoints.mpr fun g =>
      Subtype.ext (mem_fixedPoints.mp x.val.property g)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  exact gp.card_modEq_card_fixedPoints _

theorem fixedSum [Fintype A] [MulAction G A] [Fintype (fixedPoints G A)]
    (gp : IsPGroup p G) (f : A → ZMod p)
    (inv : ∀ g : G, ∀ x, f (g • x) = f x) :
    ∑ x, f x = ∑ x : fixedPoints G A, f x.val := by
  classical
  rw [← Fintype.sum_fiberwise f f, ← Fintype.sum_fiberwise
    (fun x : fixedPoints G A => f x.val) (fun x => f x.val)]
  apply Finset.sum_congr rfl
  intro j _
  have h := fixedFiber gp f inv j
  rw [← ZMod.natCast_eq_natCast_iff, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h
  calc
    _ = ∑ _x : {x // f x = j}, j :=
      Finset.sum_congr rfl fun x _ => x.property
    _ = ∑ _x : {x : fixedPoints G A // f x.val = j}, j := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h]
    _ = _ := Finset.sum_congr rfl fun x _ => x.property.symm

def shift (g : G) (w : G → I) (x : G) : I := w (g⁻¹*x)

theorem words [Fintype G] [Fintype I] [DecidableEq G]
    (gp : IsPGroup p G) (f : (G → I) → ZMod p)
    (inv : ∀ g w, f (shift g w) = f w) :
    ∑ w, f w = ∑ i, f (fun _ => i) := by
  classical
  let : MulAction G (G → I) := {
    smul := shift
    one_smul := fun w => by change shift (1:G) w = w; funext x; simp [shift]
    mul_smul := fun a b w => by change shift (a*b) w = shift a (shift b w); funext x; simp [shift, mul_assoc] }
  let := Fintype.ofFinite (fixedPoints G (G → I))
  let e : I ≃ fixedPoints G (G → I) := {
    toFun := fun i => ⟨fun _ => i,mem_fixedPoints.mpr fun _ => rfl⟩
    invFun := fun w => w.val 1
    left_inv := fun _ => rfl
    right_inv := fun w => by
      apply Subtype.ext
      funext x
      have h : shift x w.val x = w.val x :=
        congrFun (mem_fixedPoints.mp w.property x) x
      simpa only [shift,inv_mul_cancel] using h }
  rw [fixedSum gp f inv]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem table [Fintype G] [Fintype I] [DecidableEq G]
    (gp : IsPGroup p G) (a b : (G → I) → ZMod p)
    (inv : ∀ g w, a (shift g w) * b (shift g w) = a w * b w) :
    ∑ w, a w * b w = ∑ i, a (fun _ => i) * b (fun _ => i) :=
  words gp (fun w => a w * b w) inv

end FoldPrime
