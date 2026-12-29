module

public import RankCompetition.TR05.JetClusterMidEvenSource
public import RankCompetition.TR05.JetClusterMidEvenCheck
public import RankCompetition.TR05.JetClusterMidEvenCapacity

/-! Row capacities for each type of primary source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

def enough (i : Fin A) :=
  size q s (G.f i) ≤ 2*q ∧ size q s (G.f i) + size q s i ≤ 2*q+A-1 ∧
  toRow G.batches (G.f i) Batch.n ≤ 2*q-size q s (G.f i) ∧
  A*q+s-size q s (G.f i) + size q s i ^ 2 +
    toRow G.batches (G.f i) (fun z => (z.n-1)^2) ≤
    (2*q-size q s (G.f i))*(2*q+A-1-size q s (G.f i)) +
      fromRow G.batches i (fun z => z.n ^ 2)

include G in
theorem area :
    (2*q-q)*(2*q+A-1-q)+q=q^2+A*q ∧
    (2*q-(q+1))*(2*q+A-1-(q+1))+3*q+A=q^2+A*q+2 := by
  have := G.h.six
  have := G.h.wide
  obtain ⟨r,hr⟩ : ∃ r, q=r+1 := ⟨q-1,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m, A=m+2 := ⟨A-2,by omega⟩
  rw [show 2*q-q=q by omega,show 2*q+A-1-q=q+m+1 by omega,
    show 2*q-(q+1)=r by omega,show 2*q+A-1-(q+1)=q+m by omega,hr,hm]
  constructor <;> ring

theorem active (i : Fin A) (hi : i.val < 2*s) :
    toRow G.batches (G.f i) Batch.n = 0 ∧
    toRow G.batches (G.f i) (fun z => (z.n-1)^2) = 0 := by
  obtain ⟨hw,hc⟩ := G.inbound (G.f i)
  simp only [capacity,G.jump i hi,ite_eq_right (show ¬ i.val+s < s by omega),
    ite_eq_left (show i.val+s < 3*s by omega)] at hw hc
  omega

theorem low_price (i : Fin s) : G.enough (G.low i) := by
  have hi : (G.low i).val < s := i.isLt
  have hi' : (G.low i).val < 2*s := by omega
  obtain ⟨hw,hc⟩ := G.active _ hi'
  have ha := G.h.six
  have hq := G.h.wide
  have hp := G.h.pos
  have hs := G.area.2
  have hg : q ≤ A*q := Nat.le_mul_of_pos_left _ (by omega)
  have hv : 2*q+A+s ≤ G.lowCost (fun n => n^2)+3 := by
    unfold lowCost
    norm_num
    exact G.p.save
  have hl : size q s (G.low i) = q := by unfold size;split <;> omega
  have hh : size q s (G.f (G.low i)) = q+1 := by
    simp only [size,G.jump _ hi']
    split <;> omega
  rw [enough,hh,hl,hw,hc,G.from_low i (fun n => n^2)]
  omega

theorem high_price (i : Fin s) : G.enough (G.high i) := by
  have hi : s ≤ (G.high i).val ∧ (G.high i).val < 2*s := by dsimp only [high];omega
  obtain ⟨hw,hc⟩ := G.active _ hi.2
  have ha := G.h.six
  have hq := G.h.wide
  have hs := G.area.1
  have hv := G.b.save
  have hm := G.b.mass
  have he := G.p.part
  have hg : q ≤ A*q := Nat.le_mul_of_pos_left _ (by omega)
  have ht : (q+1)^2=q^2+2*q+1 := by ring
  have hh : size q s (G.high i) = q+1 := ite_eq_left hi
  have hl : size q s (G.f (G.high i)) = q := by
    simp only [size,G.jump _ hi.2]
    split <;> omega
  rw [enough,hh,hl,hw,hc,G.from_high i (fun n => n^2)]
  norm_num [highCost,← sum_mul]
  omega

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
