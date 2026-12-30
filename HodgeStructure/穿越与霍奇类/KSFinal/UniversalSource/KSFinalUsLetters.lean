import KSFinalHwCube

namespace KSFinal
namespace UniversalSource

open HodgeWidth

universe u
variable {ι : Type u} {κ : Type*} {S : Set (Vec ι)}

def space (S : Set (Vec ι)) (U : Submodule ℚ (RatVec ι)) :=
  Submodule.span ℚ (lift '' S) ⊔ U

def complete (S : Set (Vec ι)) (U : Submodule ℚ (RatVec ι)) : Set (Vec ι) :=
  {x | x ∈ cube ι ∧ lift x ∈ space S U}

variable (U : Submodule ℚ (RatVec ι))

theorem contained (h : Signs S) : S ⊆ complete S U :=
  fun _ hs => ⟨h _ hs, show lift _ ∈ space S U from
    (show Submodule.span ℚ (lift '' S) ≤ space S U from le_sup_left) (known_letter hs)⟩

theorem complete_signs : Signs (complete S U) := fun _ h => h.1

theorem complete_paired : Paired (complete S U) := by
  intro s hs
  have e : lift (-s) = -lift s := by funext i; simp [lift]
  exact ⟨cube_pair _ hs.1,by rw [e]; exact (space S U).neg_mem hs.2⟩

theorem full_finite [Finite ι] : (complete S U).Finite :=
  cube_finite.subset fun _ h => h.1

theorem space_fixed (h : Signs S) : space (complete S U) U = space S U := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup ?_ le_rfl)
  · rw [Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  exact Submodule.span_mono (Set.image_mono (contained U h))

theorem idempotent (h : Signs S) : complete (complete S U) U = complete S U := by
  unfold complete
  rw [show space {x | x ∈ cube ι ∧ lift x ∈ space S U} U = space S U from
    space_fixed U h]

def restrict (g : ι → κ) (y : Vec κ) : Vec ι := fun i => y (g i)

def Reads (S : Set (Vec ι)) (U : Submodule ℚ (RatVec ι))
    (g : ι → κ) (B : Set (Vec κ)) : Prop :=
  Signs B ∧ ∀ y ∈ B, lift (restrict g y) ∈ space S U

theorem full_reads : Reads S U id (complete S U) :=
  ⟨complete_signs U,fun _ h => h.2⟩

theorem read_word {g : ι → κ} {B : Set (Vec κ)} (h : Reads S U g B)
    {n : ℕ} {y : Vec κ} (w : Word B n y) :
    Word (complete S U) n (restrict g y) := by
  induction w with
  | nil => exact Word.nil
  | @step n y s hs _ ih =>
    have a : restrict g s ∈ complete S U := ⟨fun i => h.1 _ hs (g i),h.2 _ hs⟩
    exact Word.step a ih

theorem source_iff (n : ℕ) (x : Vec ι) :
    Word (complete S U) n x ↔
    ∃ (κ : Type u) (g : ι → κ) (B : Set (Vec κ)) (y : Vec κ),
      Reads S U g B ∧ Word B n y ∧ restrict g y = x := by
  constructor
  · exact fun w => ⟨ι,id,complete S U,x,full_reads U,w,rfl⟩
  rintro ⟨_,g,B,y,h,w,rfl⟩
  exact read_word U h w

end UniversalSource
end KSFinal
