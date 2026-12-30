import KSFinalAsRoots

namespace KSFinal
namespace AnySource

open HodgeWidth UniversalSource

universe u
variable {ι : Type u} {α κ : Type*} {S : Set (Vec ι)}
variable (U : Submodule ℚ (RatVec ι)) (t : Tests α ι)

/-- The original generating weights need not have weight one. -/
def letters (S : Set (Vec ι)) (U : Submodule ℚ (RatVec ι)) (t : Tests α ι) :
    Set (Vec ι) := {x | x ∈ complete S U ∧ t.Quiet x}

theorem letter_iff {x : Vec ι} :
    x ∈ letters S U t ↔ x ∈ complete S U ∧ t.Integral x := by
  constructor
  · exact fun h => ⟨h.1,(t.quiet_iff h.1.1).mp h.2⟩
  exact fun h => ⟨h.1,(t.quiet_iff h.1.1).mpr h.2⟩

theorem signs : Signs (letters S U t) := fun _ h => h.1.1

theorem pairs : Paired (letters S U t) := by
  intro x h
  exact ⟨complete_paired _ _ h.1, fun a m => congrArg Neg.neg (h.2 a m)⟩

theorem letters_finite [Finite ι] : (letters S U t).Finite :=
  (full_finite (S := S) U).subset fun _ h => h.1

theorem tiny (h : ∀ a, t.half a = 1) : letters S U t = complete S U := by
  refine Set.Subset.antisymm (fun _ hx => hx.1) ?_
  exact fun _ hx => ⟨hx,fun a ha => False.elim ((Nat.ne_of_gt ha) (h a))⟩

theorem remains {x : Vec ι} {n : ℕ} (w : Word (letters S U t) n x) : t.Quiet x := by
  intro a m
  induction w with
  | nil => rfl
  | step hs _ ih => simp only [Pi.add_apply,hs.2 a m,ih]

theorem no_multiple {x : Vec ι} (h : ¬ t.Quiet x) {d : ℕ} (p : 0 < d) :
    ¬ Reach (letters S U t) (d • x) := by
  rintro ⟨n,w⟩
  refine h (fun a m => ?_)
  have e := remains U t w a m
  simp only [Pi.smul_apply,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) e

/-- In the input system only integrality is tested, with no vanishing hypothesis. -/
def Admits (S : Set (Vec ι)) (U : Submodule ℚ (RatVec ι)) (t : Tests α ι)
    (g : ι → κ) (B : Set (Vec κ)) : Prop :=
  Reads S U g B ∧ ∀ y ∈ B, t.Integral (restrict g y)

theorem admitted : Admits S U t id (letters S U t) :=
  ⟨⟨signs U t,fun _ h => h.1.2⟩,fun _ h => ((letter_iff U t).mp h).2⟩

theorem read {g : ι → κ} {B : Set (Vec κ)} (h : Admits S U t g B)
    {n : ℕ} {y : Vec κ} (w : Word B n y) :
    Word (letters S U t) n (restrict g y) := by
  induction w with
  | nil => exact Word.nil
  | @step n y s hs _ ih =>
    have a : restrict g s ∈ letters S U t :=
      (letter_iff U t).mpr ⟨⟨fun i => h.1.1 _ hs (g i), h.1.2 _ hs⟩,h.2 _ hs⟩
    exact Word.step a ih

def Occurs (S : Set (Vec ι)) (U : Submodule ℚ (RatVec ι)) (t : Tests α ι)
    (n : ℕ) (x : Vec ι) : Prop :=
  ∃ (κ : Type u) (g : ι → κ) (B : Set (Vec κ)) (y : Vec κ),
      Admits S U t g B ∧ Word B n y ∧ restrict g y = x

theorem realizes {n : ℕ} {x : Vec ι} :
    Occurs S U t n x ↔ Word (letters S U t) n x := by
  constructor
  · rintro ⟨_,g,B,y,h,w,rfl⟩
    exact read U t h w
  exact fun w => ⟨ι,id,letters S U t,x,admitted U t,w,rfl⟩

end AnySource
end KSFinal
