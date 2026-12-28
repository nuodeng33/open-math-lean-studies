import GaleLimit

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


open scoped Topology

/-- The signed multiplicity, i.e. the size of a downward jump. -/
def jump (x : C) (k : ℤ) : ℝ := cut x k - cut x (-k)

theorem two_sides (a : C) (k : ℤ) (z : C) :
    ∀ᶠ (d : ℝ) in 𝓝[>] (0:ℝ),
    center (row a k (z - (d : C))) - center (row a k (z + (d : C))) =
      jump (row a k z) k - 2 * (k : ℝ)*d := by
  filter_upwards [one_side (row a k z) k, one_side (row a k z) (-k)] with d hp hn
  have he : row a k (z - (d : C)) = row a k z + (-k) • (d : C) := by
    simp [row, sub_eq_add_neg, add_assoc]
  have he' : row a k (z + (d : C)) = row a k z + k • (d : C) := by
    simp [row, smul_add, add_assoc]
  rw [he, he', hn, hp, jump, Int.cast_neg]
  ring

namespace Block

def balance (B : Block) (z : C) : ℝ :=
  ∑ i, jump (row (B.shift i) (B.speed i) z) (B.speed i)

theorem near (B : Block) (z : C) :
    ∀ᶠ (d : ℝ) in 𝓝[>] (0:ℝ), B.wave (z - (d : C)) - B.wave (z + (d : C)) =
      B.balance z - 2 * (B.drift : ℝ)*d := by
  have h := eventually_all.mpr (fun i => two_sides (B.shift i) (B.speed i) z)
  filter_upwards [h] with d hd
  unfold wave balance drift
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hd i),
     Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Int.cast_sum]

theorem from_ae {B : Block} (h : B.simple) (z : C) :
    B.balance z = jump (row B.offset B.drift z) B.drift := by
  obtain ⟨d,⟨he,he'⟩,ha,hb⟩ := pick _ h z _
    ((B.near z).and (two_sides B.offset B.drift z))
  by_cases hd : B.drift = 0
  · simp only [hd] at ha hb
    rw [ha, hb, hd] at he
    simpa [hd,jump] using he.symm
  · rw [ite_eq_right hd] at ha hb
    rw [ha,hb] at he
    exact sub_left_inj.mp (he.symm.trans he')

end Block

theorem jumps {I : Type} [Fintype I] (v : I → Vec) (B : I → Block)
    (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0)
    (hs : ∑ i, (B i).drift • v i = 0) (he : ∃ i, (B i).drift ≠ 0)
    (ht : ∀ᵐ x ∂μ, (trace v B x)^2 = 1/4) :
    (survivors B).card = 3 ∧
      ∀ i z, (B i).balance z = jump (row (B i).offset (B i).drift z) (B i).drift := by
  obtain ⟨ha,hb⟩ := three_directions v B hn hd hs he ht
  exact ⟨ha, fun i => Block.from_ae (hb i)⟩

end GaleCharge
