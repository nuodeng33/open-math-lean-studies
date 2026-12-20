module
public import BasinShape
@[expose] public section

/-! A three-vertex test per label at L=4, not an enumeration of 16² pairs.
A linear form nonpositive on the three vertices is nonpositive on all
data of that label. Apply it once in each argument of the bilinear Gram
inequality, retaining positivity only when necessary. -/
noncomputable section
namespace MAIS.CoinLine.Mixed.Triangle

def side (i : Datum 4) : Bool := decide (p i < c i)
def y (s : Bool) : ℝ := if s then 1 else -1
def v (s : Bool) (k : Fin 3) : Point :=
  if s then (if k = 0 then (0,1) else if k = 1 then (0,4) else (3,4))
  else (if k = 0 then (2,1) else if k = 1 then (4,1) else (4,3))

theorem y_side (i : Datum 4) : y (side i) = label i := by simp [side,y,label]

variable {s : Bool} {u U : Hidden} {K : ℝ} {i j : Datum 4} {q : Row}

theorem triangular (hs : side i = s) (h : ∀ k, gate U (v s k) ≤ 0) : g U i ≤ 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hm := encoded i
  have hp : (p i:ℝ) ≤ 4 := by exact_mod_cast hm.1
  have hc : (1:ℝ) ≤ c i := by exact_mod_cast hm.2.1
  have hc' : (c i:ℝ) ≤ 4 := by exact_mod_cast hm.2.2.1
  have hp' : 0 ≤ (p i:ℝ) := by positivity
  dsimp only [g,gate,x]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases s
  · norm_num [v,gate,h20,h21] at h0 h1 h2
    have hn : ¬p i < c i := by simpa [side] using hs
    have hg : (c i:ℝ)+1 ≤ p i := by exact_mod_cast (by omega : c i + 1 ≤ p i)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) h0,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg) h1,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) h2]
  · norm_num [v,gate,h20,h21] at h0 h1 h2
    have hn : p i < c i := by simpa [side] using hs
    have hg : (p i:ℝ)+1 ≤ c i := by exact_mod_cast hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc') h0,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg) h1,
      mul_nonpos_of_nonneg_of_nonpos hp' h2]

theorem linear {a D : ℝ} {w : Point} (hs : side i = s)
    (h : ∀ k, a * gate U (v s k) ≤ D * ip w (v s k)) :
    a * g U i ≤ D * ip w (x i) := by
  let T : Hidden := (a*U.1-D,a*U.2.1-D*w.1,a*U.2.2-D*w.2)
  have he (b : Point) : gate T b = a * gate U b - D * ip w b := by
    dsimp [T,gate,ip]
    ring
  rw [← sub_nonpos,show g U i = gate U (x i) from rfl,← he]
  exact triangular (U := T) hs (fun k => by rw [he]; exact sub_nonpos.mpr (h k))

theorem from_vertices (hs : side i = s) (ht : side j = s)
    (hj : 0 < g U j)
    (h : ∀ k l, max (gate U (v s k)) 0 * max (gate U (v s l)) 0 ≤
      K * ip (v s k) (v s l)) :
    g U i * g U j ≤ K * ip (x i) (x j) := by
  have hcomm (a b : Point) : ip a b = ip b a := by unfold ip; ring
  rw [mul_comm,hcomm]
  apply linear hs
  intro k
  rw [mul_comm,hcomm]
  refine (mul_le_mul_of_nonneg_right (le_max_left _ 0) hj.le).trans ?_
  apply linear ht
  exact fun l => le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (le_max_right _ _)) (h k l)

theorem ceiling (hu : u ≤ U) (i : Datum 4) : g u i ≤ g U i := by
  unfold g gate x
  exact add_le_add (add_le_add hu.1 (mul_le_mul_of_nonneg_right hu.2.1 (by positivity)))
    (mul_le_mul_of_nonneg_right hu.2.2 (by positivity))

/-- Only one label contributes. The lower gap and the attained maximum
are exactly those in the basin lemma, not an auxiliary proxy max. -/
theorem certified_pure (hu : q.2 ≤ U) (hl : ¬off 4 q.2) (ha : 0 < -y s * q.1)
    (hk : K < q.1^2)
    (hother : ∀ k, gate U (v (!s) k) ≤ 0)
    (hg : ∀ k l, max (gate U (v s k)) 0 * max (gate U (v s l)) 0 ≤
      K * ip (v s k) (v s l)) :
    ∃ d, Pure 4 q (y s) d := by
  obtain ⟨d,hd⟩ := critical_exists hl
  have hm (i : Datum 4) (hi : i ∈ live 4 q.2) : side i = s := by
    by_contra hn
    have he : side i = (!s) := by cases s <;> cases hh : side i <;> simp [hh] at hn ⊢
    exact (mem_live.mp hi).not_ge ((ceiling hu i).trans (triangular he hother))
  refine ⟨d,hd,fun i hi => by rw [← y_side,hm i hi],?_⟩
  obtain ⟨i,hi,j,hj,he⟩ := hd.hit
  have hhi := mem_live.mp hi
  have hhj := mem_live.mp hj
  have hm' : d^2 ≤ K := by
    rw [← he,ratio,div_le_iff₀ (x_ip_pos i j)]
    exact (mul_le_mul (ceiling hu i) (ceiling hu j) hhj.le
      (hhi.le.trans (ceiling hu _))).trans (from_vertices (hm _ hi) (hm _ hj)
        (hhj.trans_le (ceiling hu _)) hg)
  have hs : (-y s * q.1)^2 = q.1^2 := by cases s <;> simp [y]
  apply sub_pos.mpr
  nlinarith only [hm',hk,hs,ha,hd.pos]

#print axioms certified_pure
end MAIS.CoinLine.Mixed.Triangle
