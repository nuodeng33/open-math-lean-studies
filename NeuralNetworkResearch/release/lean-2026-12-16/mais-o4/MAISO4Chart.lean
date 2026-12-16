import MAISO4CapBound
/-! # A single rescaled chart, invariant under all six relabelings -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

/-- Coordinates: the two diagonal deviations, pair covariance deviation,
  two centered bias deviations, two singleton covariances, singleton diagonal and bias. -/
abbrev Chart := Fin 9 → ℝ
def aperture (p : Chart) := p 0+p 1+2*p 2
def mass (p : Chart) := p 0^2+p 1^2+p 3^2+p 4^2
def gapSum (p : Chart) := p 5^2+p 6^2
def radii (p : Chart) := 11/5*gapSum p+4*(p 0^2+p 1^2)
def strain (q : ℝ) (p : Chart) := mass p+p 7^2+(off q (p 5+p 6) (p 8))^2
def fees (q : ℝ) (p : Chart) := q/1000*strain q p+q^2/10*gapSum p
def diagProd (q r : ℝ) (p : Chart) := (A q+r*p 0)*(A q+r*p 1)
def bend (p : Chart) := p 0*p 6^2+p 1*p 5^2-2*p 2*p 5*p 6
def side (q r : ℝ) (p : Chart) := A q*(p 5+p 6)^2+r*bend p

structure Sample (q r : ℝ) (p : Chart) : Prop where
  pos : 0 < r
  lt : r < 1
  money : fees q p ≤ budget q
  lo : 0 ≤ aperture p
  hi : aperture p ≤ r*radii p
  diag : 0 < 1+r*p 7
  det : (diagProd q r p-(-A q+r*p 2)^2)*(1+r*p 7) = r^2*side q r p
  cap : (-A q+r*p 2)^2 ≤ (1-r^2)^2*diagProd q r p
  risk : P q (1-r^2) = pairScaled q r (p 0) (p 2) (p 3) (p 5) +
    pairScaled q r (p 1) (p 2) (p 4) (p 6) + soloScaled q r (p 5) (p 6) (p 7) (p 8)

variable {q K r : ℝ} {p : Chart} {W : W3} {b : X3} {i j k : Fin 3}

structure Encodes (q r : ℝ) (p : Chart) (W : W3) (b : X3) (i j k : Fin 3) : Prop where
  a : G W i i = A q+r*p 0
  f : G W j j = A q+r*p 1
  g : G W i j = -A q+r*p 2
  x : G W i k = r*p 5
  y : G W j k = r*p 6
  u : G W k k = 1+r*p 7
  bi : b i = (B q+r*p 3)-r*p 5*(q/2)
  bj : b j = (B q+r*p 4)-r*p 6*(q/2)
  bk : b k = r*p 8

theorem encode (q : ℝ) (hr : 0 < r) (W : W3) (b : X3) (i j k : Fin 3) :
    ∃ p : Chart, Encodes q r p W b i j k := by
  let d := fun a : ℝ => a/r
  refine ⟨![d (G W i i-A q),d (G W j j-A q),d (G W i j+A q),
    d (b i+G W i k*(q/2)-B q),d (b j+G W j k*(q/2)-B q),d (G W i k),d (G W j k),
    d (G W k k-1),d (b k)],?_⟩
  constructor <;> simp [d,mul_div_cancel₀ _ hr.ne']

theorem Encodes.fees_eq (h : Encodes q r p W b i j k) :
    r^2*fees q p = q/1000*centerError q W b i j k+q^2/10*disp W i j k := by
  unfold fees strain gapSum mass centerError disp penalty off
  rw [h.a,h.f,h.x,h.y,h.u,h.bi,h.bj,h.bk]
  ring

theorem Encodes.opening (h : Encodes q r p W b i j k) (hp : Patch K W b i j k) (hr : 0 < r) :
    0 ≤ aperture p ∧ aperture p ≤ r*radii p := by
  have hl := G_bound W i j
  have hu := hp.opening (A q)
  rw [h.a,h.f,h.g] at hl
  rw [h.a,h.f,h.g,h.x,h.y] at hu
  unfold aperture radii gapSum
  constructor
  · apply nonneg_of_mul_nonneg_right _ hr
    linarith only [hl]
  · apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hu]

theorem Encodes.det (h : Encodes q r p W b i j k) :
    (diagProd q r p-(-A q+r*p 2)^2)*(1+r*p 7) = r^2*side q r p := by
  have hc := G_det W i j k
  rw [h.a,h.f,h.g,h.x,h.y,h.u] at hc
  unfold diagProd side bend
  linear_combination hc

#print axioms Encodes.det

theorem sample_exists (h : Admissible q K) : ∀ᶠ r in small, ∃ p, Sample q r p := by
  filter_upwards [caps h] with r hc
  obtain ⟨hr,ht⟩ := hc.2.2
  obtain ⟨W,b,hw,he⟩ := attainment 2 3 (show 0 ≤ 1-q by linarith [h.hu])
    (by linarith [h.hq]) (show 0 ≤ 1-r^2 by nlinarith) (by nlinarith)
  change tiedRisk (1-q) W b = P q (1-r^2) at he
  obtain ⟨i,j,k,ij,ik,jk,hp⟩ := h.cover W b ⟨h.hq,h.hu,he.le.trans hc.2.1.le⟩
  obtain ⟨p,e⟩ := encode q hr W b i j k
  have ho := e.opening hp hr
  refine ⟨p,hr,ht,?_,ho.1,ho.2,?_,e.det,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    rw [e.fees_eq]
    linarith only [pinning h.toReference ij ik jk hp,hc.1,he]
  · rw [←e.u]
    linarith only [(hp.bounds k).1]
  · have hx : |G W i j| ≤ (1-r^2)*Real.sqrt (G W i i)*Real.sqrt (G W j j) := hw i j ij
    have hy := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (show 0 ≤ G W i i by linarith [(hp.bounds i).1]),
      Real.sq_sqrt (show 0 ≤ G W j j by linarith [(hp.bounds j).1]),e.g,e.a,e.f] at hy
    unfold diagProd
    exact hy.trans_eq (by ring)
  · rw [←he,triple_cost h.hq.le (by linarith [h.hu]) W b i j k ij ik jk,
      e.a,e.f,e.g,e.x,e.y,e.u,e.bi,e.bj,e.bk]
    rfl

#print axioms sample_exists

end
end MAIS.O4.Endpoint
