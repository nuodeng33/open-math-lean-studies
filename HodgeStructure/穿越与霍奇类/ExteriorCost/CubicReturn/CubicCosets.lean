import CubicMeans

namespace CubicReturn

variable {I J : Type*} [Fintype I] [Fintype J]
  {p x : I → ℝ} {q y : J → ℝ}

theorem aboveChord (r : ℕ) (hp : Law p) {u : ℝ} (hu : 1/2 ≤ u) (hu1 : u < 1)
    (ha : ∀ i, 2*u-1 ≤ x i) (hb : ∀ i, x i ≤ 1) (hx : avg p x = u) :
    avg p (fun i => x i^r) ≤ (1+(2*u-1)^r)/2 := by
  let a := 2*u-1
  have h0 : 0 ≤ a := by unfold a; linarith
  have hh (i : I) : 0 + (1-a)*x i^r + 0*x i ≤
      (a^r-a)+(1-a^r)*x i+0*x i := by
    linarith [chord r h0 (ha i) (hb i)]
  have h := avgLe hp hh
  rw [affineAvg hp (fun i => x i^r) x,affineAvg hp x x,hx] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1-a by unfold a;linarith)
  unfold a at *
  linarith

theorem belowTangent (r : ℕ) (hp : Law p) {u : ℝ} (hu : 0 ≤ u)
    (ha : ∀ i, 0 ≤ x i) (hx : avg p x = u) :
    u^r ≤ avg p (fun i => x i^r) := by
  have hh (i : I) : (u^r-r*u^(r-1)*u)+((r:ℝ)*u^(r-1))*x i + 0*x i ≤
      x i^r := by linarith [tangent r hu (ha i)]
  have h := avgLe hp hh
  rw [affineAvg hp x x,hx] at h
  linarith

theorem signedMeans (r : ℕ) (hp : Law p) (hq : Law q) {u : ℝ}
    (hu : 1/2 < u) (hu1 : u < 1)
    (ha : ∀ i, 2*u-1 ≤ x i) (hb : ∀ i, x i ≤ 1) (hx : avg p x = u)
    (hy : ∀ j, 0 ≤ y j) (hm : avg q y = u) :
    (avg p (fun i => x i^r)-avg q (fun j => y j^r))/2 < 1/4 := by
  have h1 := aboveChord r hp hu.le hu1 ha hb hx
  have h0 : 0 < u := by linarith
  have h2 := belowTangent r hq h0.le hy hm
  have h3 := pow_le_pow_left₀ (show 0 ≤ 2*u-1 by linarith) (show 2*u-1 ≤ u by linarith) r
  linarith [pow_pos h0 r]

theorem signBound (n : ℕ) (hn : 1 ≤ n) (hp : Law p) (hq : Law q) {u : ℝ}
    (hu : 1/2 < u) (hu1 : u < 1)
    (ha : ∀ i, 2*u-1 ≤ x i) (hb : ∀ i, x i ≤ 1) (hx : avg p x = u)
    (hy : ∀ j, 0 ≤ y j) (hm : avg q y = u) :
    (avg p (fun i => x i^(2*n+1))-avg q (fun j => y j^(2*n+1)))/2 <
      (1-(1/4:ℝ)^n)/3 := by
  have h1 := signedMeans (2*n+1) hp hq hu hu1 ha hb hx hy hm
  have h2 : (1/4:ℝ)^n ≤ 1/4 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num) hn
  linarith

end CubicReturn
