module

public import RankCompetition.TR05.FanSupply
public import RankCompetition.TR05.BundleTop

/-!
Under the dimension bound there is an inexpensive choice of
the number of colors as soon as the usual splitting test fails.
Only an upper bound on the tail dimension enters this cost.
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

open Confluence.Band Bundles
variable {r h R c N M : ℕ}

theorem Supply.mono {p : Full n} (hs : Supply p S M) (hn : N ≤ M) :
    Supply p S N := fun W _ o h => hs W o (h.trans hn)

theorem Supply.size_le {p : Full n} (hs : Supply p S N) :
    N ≤ size n S := by
  by_cases hp : 0 < N
  · obtain ⟨a,ha,_⟩ := hs (Fin N) ⟨0,hp⟩ (by simp)
    have hi : Function.Injective a := by
      intro i j he
      exact ha.agrees (Close.refl _) (by rw [he]; exact Close.refl _)
    have := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin,card_cell] at this
    exact this
  omega

def reserve (h : ℕ) := cost h (4*h*h)

theorem reserve_le (hh : 2 ≤ h) : reserve h ≤ 12*h^3 := by
  obtain ⟨x,rfl⟩ : ∃ x, h=x+2 := ⟨h-2,by omega⟩
  unfold reserve cost
  nlinarith [Nat.zero_le (x^3)]

theorem reserve_ge (h : ℕ) : 4*h*(h+h) ≤ reserve h := by
  unfold reserve cost
  nlinarith [Nat.zero_le ((4*h*h+1)*(h+1))]

theorem select (ha : r*(c+h) ≤ c*M) (hc : 0 < c) (hh : 2 ≤ h) (hr : c < r)
    (ht : M < 4*h*(c+h)) :
    ∃ R, h ≤ R ∧ r+R ≤ M ∧ r*h ≤ c*R ∧ cost h R ≤ reserve h := by
  have hm : r < 4*h*c := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (c+h))
    exact ha.trans_lt ((Nat.mul_lt_mul_of_pos_left ht hc).trans_eq (by ring))
  have h₁ : r+h ≤ M := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [ha,Nat.mul_le_mul_right h hr.le]
  have hx : r*h ≤ c*(M-r) := by
    rw [Nat.mul_sub]
    rw [Nat.mul_add] at ha
    rw [mul_comm r c] at ha
    omega
  have hy : r*h ≤ c*(4*h*h) := (Nat.mul_le_mul_right h hm.le).trans (by ring_nf; exact le_rfl)
  refine ⟨min (M-r) (4*h*h),le_min (by omega) (by nlinarith),by omega,?_,
    mono_cost (min_le_right _ _)⟩
  rw [mul_min]
  exact le_min hx hy

theorem small_axis {p : Full n} (hr : 2 ≤ r) (hc : 0 < c) (hh : 2 ≤ height n S)
    (ha : r*(c+height n S) ≤ c*size n S)
    (hb : ¬ Pay c (height n S) (size n S) r)
    (hs : Supply p S (reserve (height n S))) :
    height n S ≤ c ∧ size n S < 4*height n S*(c+height n S) := by
  have he := lt_of_not_ge fun h => hb (pay_of_room hr hc (by omega) ha h)
  refine ⟨le_of_not_gt fun h => ?_,he⟩
  have hl := (reserve_ge _).trans hs.size_le
  exact he.not_ge ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h.le _)).trans hl)

end RankCompetition.TR05.Fan
