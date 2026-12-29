module

public import LogRank.TallyFinal
public import LogRank.BlockFactor

/-! Represent an unambiguous partition by the intersection table of cliques and stable sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


/-- The 1-entries are partitioned by r labeled rectangles. -/
structure Unique (f : X → Y → Bool) (L : X → Set (Fin r)) (B : Y → Set (Fin r)) : Prop where
  accept : ∀ x y, f x y = true ↔ ∃ i, i ∈ L x ∧ i ∈ B y
  atMost : ∀ x y i j, i ∈ L x → i ∈ B y → j ∈ L x → j ∈ B y → i = j

variable {f : X → Y → Bool} {L : X → Set (Fin r)} {B : Y → Set (Fin r)}

theorem Unique.width (p : Unique f L B) : PolygonXC.Width (bitMatrix f) r := by
  refine ⟨fun x i => if i ∈ L x then 1 else 0,fun _ _ => by dsimp only; split <;> simp,
    fun y => ⟨fun i => if i ∈ B y then 1 else 0,fun _ => by dsimp only; split <;> simp,fun x => ?_⟩⟩
  rw [bitMatrix_apply]
  by_cases h : f x y = true
  · obtain ⟨i,hi,hj⟩ := (p.accept x y).mp h
    rw [ite_eq_left h,sum_eq_single i]
    · simp [hi,hj]
    · intro j _ hn
      by_cases h' : j ∈ L x
      · have : j ∉ B y := fun w => hn (p.atMost _ _ _ _ h' w hi hj)
        simp [this]
      simp [h']
    simp
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro j _
  by_cases hd : j ∈ L x
  · have : j ∉ B y := fun w => h ((p.accept x y).mpr ⟨j,hd,w⟩)
    simp [this]
  simp [hd]

theorem Unique.cover (p : Unique f L B) : Covers f true r :=
  ⟨fun i => {x | i ∈ L x},fun i => {y | i ∈ B y},p.accept⟩

/-- Simple graph given by its adjacency relation on the rectangle labels. -/
structure Graph (r : ℕ) where
  adj : Fin r → Fin r → Prop
  symm : ∀ i j, adj i j → adj j i
  irref : ∀ i, ¬ adj i i

def graph (L : X → Set (Fin r)) : Graph r where
  adj i j := i ≠ j ∧ ∃ x, i ∈ L x ∧ j ∈ L x
  symm _ _ := fun ⟨h,x,u,v⟩ => ⟨h.symm,x,v,u⟩
  irref _ := fun h => h.1 rfl

namespace Graph

variable (G : Graph r)

abbrev Clique := {S : Set (Fin r) // S.Pairwise G.adj}

abbrev Stable := {S : Set (Fin r) // S.Pairwise (fun i j => ¬ G.adj i j)}

def meet (x : G.Clique) (y : G.Stable) : Bool :=
  decide (∃ i, i ∈ x.val ∧ i ∈ y.val)

theorem unique : Unique G.meet Subtype.val Subtype.val := by
  refine ⟨fun _ _ => decide_eq_true_iff,fun x y i j hi hj ui uj => ?_⟩
  by_contra h
  exact y.property hj uj h (x.property hi ui h)

def left (i : Fin r) : G.Clique := ⟨{i},by simp⟩

def right (i : Fin r) : G.Stable := ⟨{i},by simp⟩

theorem diag (i j : Fin r) : G.meet (G.left i) (G.right j) = decide (i = j) := by
  simp [meet,left,right]

end Graph

theorem Unique.model (p : Unique f L B) :
    ∃ (l : X → (graph L).Clique) (e : Y → (graph L).Stable),
      ∀ x y, (graph L).meet (l x) (e y) = f x y := by
  let l (x : X) : (graph L).Clique :=
    ⟨L x,fun _ u _ v h => ⟨h,x,u,v⟩⟩
  let e (y : Y) : (graph L).Stable := ⟨B y,by
    rintro i hi j hj h ⟨_,x,hu,hv⟩
    exact h (p.atMost _ _ _ _ hu hi hv hj)⟩
  refine ⟨l,e,fun x y => Bool.eq_iff_iff.mpr ?_⟩
  exact ((graph L).unique.accept (l x) (e y)).trans (p.accept _ _).symm

end LogRank.Tally
