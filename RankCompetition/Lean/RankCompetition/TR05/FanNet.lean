module

public import RankCompetition.TR05.FanZero
public import RankCompetition.TR05.FanStar

/-!
Build a linear projection with signed coordinate images. Each input
site links to one intermediate site, then to the designated output.
A separation condition on rectangles protects these relations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices

abbrev Sites (A B : Type) := A ⊕ A ⊕ (B × Bool)

def endpt (b : B × Bool) : Sites A B := .inr (.inr b)
def via (i : A) : Sites A B := .inr (.inl i)

def sign (t : Bool) (v : B → ℝ) := if t then -v else v

def mark (b : B × Bool) : B → ℝ := sign b.2 (delta b.1)

def dye (f : A → B × Bool) : Sites A B → B → ℝ :=
  Sum.elim (fun i => mark (f i)) (Sum.elim (fun i => -mark (f i)) mark)

variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

def Alone (s : Sites A B → Cell n S) (u v : Sites A B) :=
  ∀ j, Box (s u) (s v) (s j) → j = u ∨ j = v

structure Net (n : Fin d → ℕ) (S : Finset (Fin d)) (A B : Type) where
  atSite : Sites A B → Cell n S
  inj : Function.Injective atSite
  near : ∀ i, Alone atSite (.inl i) (via i)
  far : ∀ i b, Alone atSite (via i) (endpt b)
  ends : ∀ b, Alone atSite (endpt (b,true)) (endpt (b,false))

namespace Net

variable (P : Net n S A B) (p : Full n) (f : A → B × Bool)

def color : Cell n S → B → ℝ := Function.extend P.atSite (dye f) 0

theorem at_color (i : Sites A B) : P.color f (P.atSite i) = dye f i :=
  P.inj.extend_apply _ _ i

theorem away {q : Cell n S} (h : q ∉ Set.range P.atSite) : P.color f q = 0 := by
  rw [color,Function.extend_apply' _ _ _ h]
  rfl

def project := Vertices.extend (chart p S) (P.color f)

theorem proj (q : Cell n S) :
    P.project p f (Vertices.point (chart p S) q) = P.color f q :=
  extend_apply _ _ _

def adjuster [Fintype B] : (B → ℝ) →ₗ[ℝ] (Cell n S → ℝ) :=
  Fintype.linearCombination ℝ
    (fun b => Vertices.point (chart p S) (P.atSite (endpt (b,false))))

@[simp] theorem adjuster_at [Fintype B] (b : B) :
    P.adjuster p (delta b) =
      Vertices.point (chart p S) (P.atSite (endpt (b,false))) := by
  simp [adjuster,Fintype.linearCombination_apply,delta,Pi.single_apply,ite_smul]

def diff [Fintype B] (q : Cell n S) :=
  Vertices.point (chart p S) q - P.adjuster p (P.color f q)

variable [Fintype B]

theorem tie_diff {i j : Sites A B} (hi : i ≠ j)
    (ha : Alone P.atSite i j) (he : dye f i + dye f j = 0) :
    P.diff p f (P.atSite i) + P.diff p f (P.atSite j) ∈
      zeros (chart p S) (P.project p f) := by
  rw [diff,diff,← add_sub_add_comm,← map_add,P.at_color,P.at_color,he,map_zero,sub_zero]
  apply tie p _ _ _ (P.inj.ne hi)
  · intro q hq h₁ h₂
    rw [P.proj]
    apply P.away
    rintro ⟨u,rfl⟩
    exact (ha u hq).elim (fun h => h₁ (congrArg _ h)) (fun h => h₂ (congrArg _ h))
  rw [P.proj,P.proj,P.at_color,P.at_color,he]

end Net

end RankCompetition.TR05.Fan
