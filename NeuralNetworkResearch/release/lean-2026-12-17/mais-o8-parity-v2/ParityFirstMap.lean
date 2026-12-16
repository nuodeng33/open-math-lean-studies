import ParityVelocity

/-! Identity (3), now in physical w units on ℝ², with *all* masks
    weakly compatible at cuts. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Length827Trap

def q₀ : ℝ := 49618309/49620000
def firstMap (m : Choice) (w : W) : W := q₀⁻¹ • (w + drift m)
def nextMap (v : W) : W := q₀⁻¹ • (v - drift Length827Bridge.full)

theorem q₀_room : 1/(256*(827:ℝ)^2) < q₀ ∧ q₀ < 1-3/(10*12*827) ∧ q₀ < 1 := by
  norm_num [q₀]

theorem advance_eq (m : Choice) (w : W) :
    Plane.advance (Length827Bridge.forward m) w = firstMap m w := by
  apply Prod.ext
  · simp only [Plane.advance,firstMap,Prod.smul_fst,Prod.fst_add,smul_eq_mul,first_coord,
      Length827Bridge.forward,Length827Bridge.translation]
    push_cast
    norm_num only [q₀,s,t,Length827Bridge.qDen,Length827Grid.D,
      Int.cast_ofNat,Int.cast_mul]
    ring
  · simp only [Plane.advance,firstMap,Prod.smul_snd,Prod.snd_add,smul_eq_mul,second_coord,
      Length827Bridge.forward,Length827Bridge.translation]
    push_cast
    norm_num only [q₀,s,t,Length827Bridge.qDen,Length827Grid.D,
      Int.cast_ofNat,Int.cast_mul]
    ring

theorem back_eq (w : W) : Plane.advance back w = nextMap w := by
  have h := advance_eq Length827Bridge.full (-w)
  rw [Length827Bridge.full_eq] at h
  have h1 : Plane.advance back w = -Plane.advance (offset 68) (-w) := by
    ext <;> simp only [Plane.advance,back,Prod.fst_neg,Prod.snd_neg,Int.cast_neg] <;> ring
  rw [h1,h]
  unfold nextMap firstMap
  rw [←smul_neg,neg_add_rev,neg_neg,add_comm,sub_eq_add_neg]

theorem polygon_transfer {b : Bool} {w : W} {m : Choice}
    (h : w ∈ polygon b) (hm : compatible m w) :
    Plane.positive (firstMap m w) ∧ (∀ i, 1 ≤ i → i ≤ 68 → 0 < lin (cut i) (firstMap m w)) ∧
    nextMap (firstMap m w) ∈ core (!b) ∧
    ∀ a ∈ region (!b), strictMargin (slack b) a (nextMap (firstMap m w)) := by
  simpa only [advance_eq,back_eq] using real_trap h hm

theorem stable_transfer :
    ∃ δ > (0:ℝ), ∀ (b : Bool) (w : W) (m : Choice),
       w ∈ polygon b → compatible m w → ∀ v z : W,
       dist v (firstMap m w) < δ →
       dist z (nextMap (firstMap m w)) < δ → Plane.positive v ∧ z ∈ core (!b) := by
  simpa only [advance_eq,back_eq] using robust

end MAIS.CoinLine.Parity.Original
