module

public import StructureCompetition.PencilSelection.JetSeeds

/-!
# Horner lists model all coefficients of real polynomial families

ONE-DIRECTION.md §1. Carry a real polynomial identity at each cons.
Consequently the empty list represents the zero polynomial everywhere,
and convolution agrees with multiplication before any row is selected.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

inductive PolyModels (p : SeedVector) : JetPoly → (SeedVector → ℝ[X]) → Prop
  | nil : PolyModels p [] (fun _ => 0)
  | cons {a : DyadicJet} {P : JetPoly} {u : SeedVector → ℝ} {f : SeedVector → ℝ[X]}
      (ha : JetModels p a u) (hp : PolyModels p P f) :
      PolyModels p (a::P) (fun x => X*f x+C (u x))

variable {p : SeedVector} {P Q : JetPoly} {f g : SeedVector → ℝ[X]}
  {a : DyadicJet} {u : SeedVector → ℝ}

theorem PolyModels.row (h : PolyModels p P f) (i : ℕ) :
    JetModels p (jetAt P i) (fun x => (f x).coeff i) := by
  induction h generalizing i with
  | nil => simpa only [jetAt,List.getElem?_nil,Option.getD_none,coeff_zero] using models_nil p
  | cons ha hp ih =>
    cases i with
    | zero =>
      simp only [coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add]
      exact ha
    | succ j =>
      simp only [coeff_add,coeff_X_mul,coeff_C_succ,add_zero]
      exact ih j

theorem JetModels.singleton (h : JetModels p a u) :
    PolyModels p [a] (fun x => C (u x)) := by
  simpa only [mul_zero,zero_add] using PolyModels.cons h PolyModels.nil

theorem PolyModels.shift (h : PolyModels p P f) :
    PolyModels p (jetNil::P) (fun x => X*f x) := by
  simpa only [map_zero,add_zero] using PolyModels.cons (models_nil p) h

theorem PolyModels.plus (h : PolyModels p P f) (k : PolyModels p Q g) :
    PolyModels p (jetPlus P Q) (fun x => f x+g x) := by
  induction h generalizing Q g with
  | nil => simpa only [jetPlus,zero_add] using k
  | @cons b R v r hb hr ih =>
    cases k with
    | nil => simpa only [jetPlus,add_zero] using PolyModels.cons hb hr
    | cons hc hs =>
      rw [jetPlus]
      convert PolyModels.cons (hb.add hc) (ih hs) using 1
      funext x
      rw [map_add]
      ring

theorem PolyModels.times (h : PolyModels p P f) (ha : JetModels p a u) :
    PolyModels p (jetTimes a P) (fun x => C (u x)*f x) := by
  induction h with
  | nil => simpa only [jetTimes,List.map_nil,mul_zero] using PolyModels.nil (p := p)
  | cons hb _ ih =>
    convert PolyModels.cons (ha.mul hb) ih using 1
    · rfl
    funext x
    rw [map_mul]
    ring

theorem PolyModels.product (h : PolyModels p P f) (k : PolyModels p Q g) :
    PolyModels p (jetProduct P Q) (fun x => f x*g x) := by
  induction h with
  | nil => simpa only [jetProduct,zero_mul] using PolyModels.nil (p := p)
  | cons ha _ ih =>
    rw [jetProduct]
    convert (k.times ha).plus ih.shift using 1
    funext x
    ring

end
end StructureCompetition.PencilSelection
