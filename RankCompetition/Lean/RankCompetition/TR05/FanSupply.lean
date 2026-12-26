module

public import RankCompetition.TR05.FanActors

/-!
A sufficient supply of separated words. The estimate depends on
the number of colors and the angular dimension, independently of
the number of all coefficient rows needed later.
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
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

def cost (h R : ℕ) := (R+1)*(h+1) + 1 + 2*R

def Supply (p : Full n) (S : Finset (Fin d)) (N : ℕ) :=
  ∀ (W : Type) [Fintype W] (o : W), Fintype.card W ≤ N →
    ∃ a : W → Cell n S, Code a ∧ a o = origin p S

theorem supply_binary {N m : ℕ} (p : Full n) (hn : ∀ i, 2 ≤ n i) (hm : 7*m ≤ S.card)
    (hh : N^3 * 3^m < 4^m) : Supply p S N := by
  intro W _ o hw
  exact binary p o hn hm (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 3)) hh)

theorem mono_cost {h R R' : ℕ} (hR : R ≤ R') : cost h R ≤ cost h R' := by
  unfold cost
  gcongr

theorem pool_cost [Fintype K] [Fintype B] (H : Labels I) (U : Finset I)
    (hs : U.card ≤ Fintype.card B) :
    Fintype.card (Pool H U K B) ≤ cost (Fintype.card K) (Fintype.card B) := by
  have hu : (simple H U).card ≤ Fintype.card B :=
    (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans hs
  simp only [Pool,Keys,Words,Tips,Actors,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_coe,cost]
  have := Nat.mul_le_mul_right (Fintype.card K) (Nat.add_le_add_right hu 1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

variable [Fintype I] [Fintype B] [Fintype L]
  {p : Full n} (F : Face p S) (H : Labels I) (U : Finset I)

theorem of_supply (hb : Balanced H U) (g : I → Coord p S → B)
    (hinj : ∀ i, Function.Injective (g i))
    (hg : ∀ k, k ≠ F.e → g H.a k = g H.b k)
    (hs : U.card ≤ Fintype.card B)
    (hd : Fintype.card I + Fintype.card B ≤ Fintype.card (Cell n S))
    (hc : ∀ b, (U.filter (fun i => b ∈ Set.range (g i))).card ≤ Fintype.card L)
    (hh : Supply p S (cost (Fintype.card (Coord p S)) (Fintype.card B))) :
    Possible (chart p S) H F.e U L := by
  obtain ⟨a,ha,ho⟩ := hh (Pool H U (Coord p S) B) (.inl none) (pool_cost _ _ hs)
  let z : Actors H U → Coord p S → B := fun i => g (name H U i)
  let T := F.tile none a ha ho
  let P := F.output none z ha ho
  have ht : ∀ i ∈ simple H U, Ordinary p (actor H U a i) P (g i) := by
    intro i hi
    have h := F.main none z ha ho (slot H U i) (by simp [slot_at H U hi])
    have he : z (slot H U i) = g i := congrArg g (name_at H U hi)
    rw [he] at h
    exact h
  have hp : P.ker ≤ zeros (chart p S) P := T.net.total p (F.assignment none z)
  have hc' : Vertices.Pair (chart p S) F.e F.f F.q P (g H.b) :=
    F.twin none z ha ho (hinj H.b)
  refine (decode hb hinj hg hp (actors_separated H U F a ha ho) hc' ht).possible hd ?_
  intro b
  refine (le_of_eq (congrArg Finset.card ?_)).trans (hc b)
  ext i; simp

end RankCompetition.TR05.Fan
