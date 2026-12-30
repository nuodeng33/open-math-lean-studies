module

public import LogRank.ForkGapSides
public import LogRank.ForkBasics

/-! Entropy splitting and the averaged Balog–Szemerédi–Gowers bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork.Source

open scoped Classical
open LogRank.Spread
variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]


private def meanFour (X : Source G I) (f : Law G → Law G → Law G → Law G → ℝ) :=
  E X.law fun i => E X.law fun j => E X.law fun k => E X.law fun l =>
    f (X.val i) (X.val j) (X.val k) (X.val l)

private def averaged (F : Law G → ℝ) (a b c d : Law G) :=
  E (pair (plus a b) (plus c d)) fun z => F (plus (edge a b z.1) (edge c d z.2))

private theorem four_up (X : Source G I) (F : Law G → ℝ) :
    E X.down.up.law (fun z => F (X.down.up.val z)) = meanFour X (averaged F) := by
  simp only [meanFour,averaged,up,down,E_pair,E_draw]
  apply E_eq
  intro i _
  apply E_eq
  intro j _
  rw [E_swap]
  apply E_eq
  intro k _
  rw [E_swap]

private theorem avg_side (X : Source G I) : meanFour X sideH = X.up.d := by
  simp only [meanFour,sideH,d,h,up,E_pair,E_add,E_sub,E_const]
  ring

private theorem alt_side (X : Source G I) :
    meanFour X (fun a b c d => sideH a c b d) = X.up.d := by
  rw [← avg_side]
  unfold meanFour
  apply E_eq
  intro i _
  rw [E_swap]

private theorem third_side (X : Source G I) :
    meanFour X (fun a b c d => sideH b c a d) = X.up.d := by
  rw [← avg_side]
  unfold meanFour
  rw [E_swap]
  apply E_eq
  intro j _
  rw [E_swap]

theorem split (_ht : Binary G) (X : Source G I) : X.up.d + X.down.d = 2 * X.d + X.gap := by
  have hh : X.down.up.h = X.up.d - X.gap := by
    change E X.down.up.law (fun z => H (X.down.up.val z)) = _
    rw [four_up,← alt_side]
    simp only [meanFour,averaged,up_difference,gap,E_sub]
  rw [show X.down.d = 2 * X.down.h - X.down.up.h from rfl,hh,h_down]
  ring

theorem bsg_cost (ht : Binary G) (X : Source G I) : X.down.up.self ≤ 6 * X.gap := by
  have hs : X.down.up.self = meanFour X edgeCost := four_up X (fun p => R p p)
  rw [hs]
  calc
    _ ≤ meanFour X (fun a b c d => 6 * Spread.gap a b c d +
          4 * sideH b c a d - 2 * sideH a b c d - 2 * sideH a c b d) := by
      unfold meanFour
      exact E_le fun _ _ => E_le fun _ _ => E_le fun _ _ => E_le fun _ _ =>
        split_cost ht _ _ _ _
    _ = 6 * X.gap + 4 * meanFour X (fun a b c d => sideH b c a d) -
          2 * meanFour X sideH - 2 * meanFour X (fun a b c d => sideH a c b d) := by
      simp only [meanFour,gap,E_mul,E_add,E_sub]
    _ = 6 * X.gap := by rw [avg_side,alt_side,third_side]; ring

theorem gap_nn (X : Source G I) : 0 ≤ X.gap := by
  have avg_nn {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ E X.law f := by
    rw [← E_const X.law 0]
    exact E_le fun i _ => h i
  unfold gap
  exact avg_nn fun _ => avg_nn fun _ => avg_nn fun _ => avg_nn fun _ =>
    Spread.gap_nn _ _ _ _

end LogRank.Fork.Source
