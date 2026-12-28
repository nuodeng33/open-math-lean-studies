module

public import SignBudget.Model

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Four
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

/-- The positive solution is between 1 and 6. -/
def equation (k : ℝ) :=
  396698480640*k^2 - 819385902720*k - 4966079652301

theorem choose_k : ∃ k : ℝ, 0 < k ∧ equation k = 0 := by
  have h : (0:ℝ) ∈ Icc (equation 1) (equation 6) := by
    constructor <;> norm_num [equation]
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 6)
    (show ContinuousOn equation (Icc 1 6) by unfold equation; fun_prop) h
  exact ⟨k,lt_of_lt_of_le (by norm_num) hk.1,he⟩

def old4 (a b c d : ℝ) : Poly := C a*X^4 + C b*X^2 + C c*X + C d

def left (t : ℝ) := old4 1 (-7/4) (37*t/88) 0
def right (t : ℝ) := old4 1 (-11/4) (7*t/88) 0

def middle (t k : ℝ) := left t*right t +
  old4 (41/16) (-7659493/1192576) (695*t/528) (216353/108416+k/2)

def shift (t k : ℝ) :=
  old4 k (9813863/7155456 - 9*k/4) (k*t/4 - 506027*t/650496) 0

def readout (t k : ℝ) := old4
  (-37*k^2/16 - 16813941*k/16696064 + 96311906982769/51200550567936)
  (16327*k^2/2464 - 3105182161*k/601058304 + 276292327382591/65164337086464)
  (-695*k^2*t/528 + 221718377*k*t/28621824)
  (-k^3/4 - 216353*k^2/108416 - 23300562497*k/11754029056)

def finalProduct (t k v : ℝ) :=
  (C v * middle t k - shift t k) * (C v * middle t k + shift t k)

def block (t k v : ℝ) :=
  C (231/(1024*t*k)) * (finalProduct t k v + readout t k)

/-- All coefficients below cost zero. The four products form X², X⁴,
the product of the two quartics, and the final pair of octics. -/
theorem block_feasible (t k v : ℝ) : Feasible 4 (block t k v) := by
  let V := degreeLE ℝ 1
  let W := step V X X
  let U := step W (X^2) (X^2)
  have hV : Built 0 V := .start
  have hW : Built 1 W := hV.gate hV.x_mem hV.x_mem
  have h2 : (X:Poly)^2 ∈ W := by rw [sq]; exact made V X X
  have hU : Built 2 U := hW.gate h2 h2
  have h4 : (X:Poly)^4 ∈ U := by
    rw [show (X:Poly)^4 = X^2*X^2 by ring]
    exact made W _ _
  have low (a b c d : ℝ) : old4 a b c d ∈ U :=
    U.add_mem (U.add_mem (U.add_mem (scale a h4) (scale b (old h2 _ _)))
      (scale c hU.x_mem)) (hU.const_mem d)
  let T := step U (left t) (right t)
  have hT : Built 3 T := hU.gate (show left t ∈ U from low _ _ _ _)
    (show right t ∈ U from low _ _ _ _)
  have hM : middle t k ∈ T := T.add_mem (made U _ _) (old (low _ _ _ _) _ _)
  have hD : shift t k ∈ T := old (show shift t k ∈ U from low _ _ _ _) _ _
  have hR : readout t k ∈ T := old (show readout t k ∈ U from low _ _ _ _) _ _
  have hF := hT.gate (T.sub_mem (scale v hM) hD) (T.add_mem (scale v hM) hD)
  exact ⟨_,hF,scale _ (Submodule.add_mem _ (made T _ _) (old hR _ _))⟩

def seventh (x : ℝ) :=
  231*x^13 - 1638*x^11 + 5005*x^9 - 8580*x^7 + 9009*x^5 - 6006*x^3 + 3003*x

/-- The output as an integer odd polynomial and an even correction. -/
theorem block_eval {t k v : ℝ} (ht : t^2 = 1079/154) (ht0 : 0 < t)
    (hk : equation k = 0) (hk0 : 0 < k) (hv : v^2 = k) (x : ℝ) :
    (block t k v).eval x = (seventh x + (231/t)*(1-x^2)^7*(2-x^2))/1024 := by
  let B := (middle t k).eval x
  let D := (shift t k).eval x
  let W := (readout t k).eval x
  have hi : k*B^2 - D^2 + W = k*((1-x^2)^7*(2-x^2)+t*seventh x/231) := by
    simp only [B,D,W,middle,shift,readout,left,right,old4,eval_mul,
      eval_C,eval_add,eval_pow,eval_X,seventh]
    unfold equation at hk
    linear_combination
      (x^2*(-135238118400*k^2 + 5206558896*k*t^2*x^2 + 155674100736*k*t*x^5
        - 403337442816*k*t*x^3 + 409823863680*k*t*x + 1474997078016*k*x^8
        - 7430883812352*k*x^6 + 16234334350080*k*x^4 - 17837149244040*k*x^2
        + 10496364094832*k - 2816696572019)/4654595506176) * ht
      - (t*x^3/2327297753088) * hk
  simp only [block,finalProduct,eval_mul,eval_C,eval_add,eval_sub]
  change 231/(1024*t*k)*((v*B-D)*(v*B+D)+W) = _
  rw [show (v*B-D)*(v*B+D) = v^2*B^2-D^2 by ring,hv,hi]
  field_simp
  ring

end Four
end SignBudget
