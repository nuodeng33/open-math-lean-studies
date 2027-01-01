import TrioSpan
namespace TrioReduce
open TrioCore TrioSpan

def second (d : ℤ) (w : Row) : ℤ := d*total w + first w
def carry (d x y z : ℤ) : Row :=
  plus (times x (U d)) (plus (times y (V d)) (basic z))

theorem carryRel (d x y z : ℤ) : relation d (carry d x y z) :=
  relPlus (relTimes x (relU d)) (relPlus (relTimes y (relV d)) (basicRelation d z))

theorem control (d x y z : ℤ) (v : Row) :
    total (plus v (carry d x y z)) = total v + 4*x ∧
    second d (plus v (carry d x y z)) = second d v + 4*y ∧
    (plus v (carry d x y z)).e = v.e-z := by
  simp only [total,second,first,carry,plus,times,basic,U,V]
  constructor
  · ring
  constructor <;> ring

theorem residual {d : ℤ} (hd : 3 ≤ d) {w : Row} (h : relation d w)
    (he : w.e = 0) (h1 : 0 ≤ total w ∧ total w < 4)
    (h2 : 0 ≤ second d w ∧ second d w < 4) : small (12*d) w := by
  have h3 : d * second d w + last w = 0 := by
    unfold relation at h
    rw [moments] at h
    exact h
  have h4 : 0 ≤ d*total w := mul_nonneg (by omega) h1.1
  have h5 : d*total w ≤ d*3 := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h6 : 0 ≤ d*second d w := mul_nonneg (by omega) h2.1
  have h7 : d*second d w ≤ d*3 := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h8 : second d w = d*total w + (2*w.b + 4*w.c + 6*w.e) := rfl
  have h9 : total w = w.a + w.b + w.c + w.e := rfl
  unfold last at h3
  simp only [small,abs_le]
  omega

theorem sufficesFee {d : ℤ} (hd : 3 ≤ d) : enough d (576*d^3) := by
  intro v hv
  have entry : ∀ w : Row, relation d w → small (12*d) w → Generated d (576*d^3) w := by
    intro w h s
    refine Generated.input w h ?_
    have hU := TrioCost.upper hd s
    linarith only [hU]
  have gU := entry (U d) (relU d) (by simp only [small,U,abs_le];omega)
  have gV := entry (V d) (relV d) (by simp only [small,V,abs_le];omega)
  have gB := entry (basic 1) (basicRelation d 1) (by simp only [small,basic,abs_le];omega)
  let x := -(total v / 4)
  let y := -(second d v / 4)
  have gA : Generated d (576*d^3) (basic v.e) := by
    rw [show basic v.e = times v.e (basic 1) by
      simp only [basic,times,Row.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩]
    exact Generated.scale _ gB
  have gH : Generated d (576*d^3) (carry d x y v.e) :=
    .add (.scale x gU) (.add (.scale y gV) gA)
  have hW := relPlus hv (carryRel d x y v.e)
  obtain ⟨h0,h1,h2⟩ := control d x y v.e v
  have hG := entry _ hW (residual hd hW (by omega) (by rw [h0];unfold x;omega)
                        (by rw [h1];unfold y;omega))
  have tr := Generated.add hG (Generated.scale (-1) gH)
  have drop (w : Row) : plus (plus v w) (times (-1) w) = v := by
    cases v
    simp only [plus,times,Row.mk.injEq]
    omega
  rwa [drop] at tr

end TrioReduce
