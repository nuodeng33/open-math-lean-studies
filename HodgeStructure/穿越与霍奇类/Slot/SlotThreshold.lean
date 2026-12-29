import SlotLarge

noncomputable section
open Finset
namespace SlotCharge

variable {ι X Y P : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y] [Fintype P]

structure Data (ι X Y P : Type) [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Y] [Fintype P] where
  small : X → ℝ
  big : Y → ℝ
  need : X → ι → ℝ
  offer : P → ι → ℝ
  weight : P → ι → ι → ℝ
  charge : Y → P → ℝ
  hn : ∀ x, small x ≤ 3 * ∑ i, need x i
  hh : ∀ i, ∑ x, need x i ≤ ∑ p, offer p i
  hp : ∀ p i, 0 ≤ offer p i
  hz : ∀ p, Slots (offer p) (weight p)
  hm : ∀ y, big y ≤ ∑ p, charge y p
  hc : ∀ p, Large (∑ y, charge y p) (energy (weight p))

def total (d : Data ι X Y P) := ∑ p, energy (d.weight p)

def emitted (d : Data ι X Y P) := (∑ x, d.small x) + ∑ y, d.big y

theorem budget (d : Data ι X Y P) (hm : 4 ≤ Fintype.card ι) :
    3 * emitted d ≤ 11 * total d := by
  have low := smallTransfer _ _ _ _ hm d.hn d.hh d.hp (fun p => edges (d.hz p))
  have high := largeTransfer _ _ _ d.hm d.hc
  unfold total emitted
  linarith

theorem threshold (d : Data ι X Y P) (h : 0 < total d)
    (he : 4 * total d ≤ emitted d) : Fintype.card ι ≤ 3 := by
  by_contra! hn
  linarith [budget d (by omega)]

theorem unbalanced22 (d : Data ι X Y P) (h : 0 < total d) (h22 : Fintype.card ι = 22) :
    emitted d < 4 * total d := by
  by_contra! hh
  have := threshold d h hh
  omega

end SlotCharge
