import SixthPacketFirstShape
import SixthPacketDeepShape
import SixthRatJetNaturality

/-! The two boundary tests needed to exclude unrecorded scales.
The first has all weighted label slots zero. The second is the common
face between the translated shallow and deep weights. Its six controlling
rows force every coordinate whose weight changes to vanish. -/
namespace MF25.ReflectionSixthPacket.Boundary
open RatJet RatJet.Sixth RatJet.Sixth.Solution
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 48000
variable {K : Type} [Field K] [CharZero K]

theorem zero_solution : First.table.rows (0 : ℕ → K) := by
  have h : ∀ i : Fin 11, evalR 42 (0 : ℕ → ℚ) (First.table.row i)=0 := by
    decide +kernel
  let f : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
  have e : f ∘ (0 : ℕ → ℚ) = (0 : ℕ → K) := by funext j;simp
  intro i
  have u := evalR_naturality 42 f (0 : ℕ → ℚ) (First.table.row i)
  rw [h,map_zero,e] at u
  exact u.symm

theorem side_zero (x : ℕ → K) (h : First.table.rows x) (hw : x 13=0) :
    x 5=0 := by
  have p : evalR 42 x First.last1=0 := ((First.table_valid K x).mp h).2.1
  rw [First.lastP,P,hw] at p
  have eq : x 5^2=0 := by linear_combination (360/5920)*p
  exact (sq_eq_zero_iff.mp eq)

theorem first_infinity (x : ℕ → K) (fixed : Data.fixed 0 x) (h : First.table.rows x) :
    x=0 := by
  obtain ⟨_,p,q⟩ := (First.table_valid K x).mp h
  change evalR 42 x First.last1=0 at p
  change evalR 42 x First.last3=0 at q
  rw [First.lastP] at p
  rw [First.lastQ] at q
  have hl : ell x=0 := by
    rw [ell,fixed 11 (by decide) (by decide),fixed 10 (by decide) (by decide)]
    simp
  have hw : x 13=0 := by
    by_contra ne
    exact (first_split p q ne).2.1 hl
  have he := side_zero x h hw
  let z : First.table.Solutions (0 : ℕ → K) := ⟨x,fixed,h⟩
  let z₀ : First.table.Solutions (0 : ℕ → K) := ⟨0,fun _ _ _ => rfl,zero_solution⟩
  have e : z=z₀ := by
    apply (First.table.eliminate _ (First.table_valid K)).injective
    exact Subtype.ext (Prod.ext he hw)
  exact congrArg Subtype.val e

def jump (i : ℕ) : ℕ :=
  if i=13 then 2 else if i=0 ∨ i=1 ∨ i=5 ∨ i=6 ∨ i=7 then 1 else 0

def gain (i : Fin 11) : ℕ :=
  if i.val=1 ∨ i.val=3 then 2 else if i.val=0 ∨ i.val=2 ∨ i.val=4 ∨ i.val=9 then 1 else 0

def height : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,i,k => jump i*(k%64)+height n (i+1) (k/64)

def common (i : Fin 11) : RP :=
  (Deep.table.row i).filter fun m => height 42 0 m.1 == gain i

def intermediate (x : ℕ → K) := ∀ i, evalR 42 x (common i)=0

private def first0 : Form :=
  (.add (.add (.scale (2/3) (.input 5)) (.scale (3/8) (.input 10))) (.scale (1/40) (.input 13)))

private def first1 : Form :=
  (.add (.scale (2/3) (.input 5)) (.scale (2/5) (.input 13)))

private def first6 : Form :=
  (.add (.add (.scale (1/9) (.input 5)) (.scale (1/16) (.input 10))) (.scale (1/240) (.input 13)))

private def first7 : Form :=
  (.scale (4/3) (.input 5))

theorem first_closed (x : ℕ → K) (h : First.table.rows x) (hw : x 13=0) :
    x 0=3*x 10/8 ∧ x 1=0 ∧ x 5=0 ∧ x 6=x 10/16 ∧ x 7=0 := by
  have he := side_zero x h hw
  have rest := ((First.table_valid K _).mp h).1
  have h0 : x 0=evalR 42 x First.value0 := rest 0 (by decide)
  rw [Form.literal x first0 First.value0 (by decide +kernel)] at h0
  norm_num [first0,Form.eval,he,hw] at h0
  have h1 : x 1=evalR 42 x First.value1 := rest 1 (by decide)
  rw [Form.literal x first1 First.value1 (by decide +kernel)] at h1
  norm_num [first1,Form.eval,he,hw] at h1
  have h6 : x 6=evalR 42 x First.value6 := rest 6 (by decide)
  rw [Form.literal x first6 First.value6 (by decide +kernel)] at h6
  norm_num [first6,Form.eval,he,hw] at h6
  have h7 : x 7=evalR 42 x First.value7 := rest 7 (by decide)
  rw [Form.literal x first7 First.value7 (by decide +kernel)] at h7
  norm_num [first7,Form.eval,he] at h7

  exact ⟨by linear_combination h0,h1,he,by linear_combination h6,h7⟩

private def edge0 : Form :=
  (.add (.scale (2/3) (.input 5)) (.scale (-1/2) (.input 7)))

private def edge1 : Form :=
  (.add (.add (.add (.scale (40) (.mul (.input 0) (.input 1))) (.scale (-1) (.mul (.input 5) (.input 7)))) (.scale (-7/24) (.mul (.input 10) (.input 13)))) (.scale (1/3) (.mul (.input 11) (.input 13))))

private def edge2 : Form :=
  (.add (.scale (8) (.input 0)) (.scale (-8) (.input 1)))

private def edge3 : Form :=
  (.add (.add (.add (.add (.add (.add (.add (.scale (88) (.mul (.input 0) (.input 1))) (.scale (-40/3) (.mul (.input 0) (.input 5)))) (.scale (-40/3) (.mul (.input 1) (.input 5)))) (.scale (4/3) (.mul (.input 5) (.input 5)))) (.scale (-12) (.mul (.input 0) (.input 7)))) (.scale (5/2) (.mul (.input 5) (.input 7)))) (.scale (7/24) (.mul (.input 10) (.input 13)))) (.scale (-1/3) (.mul (.input 11) (.input 13))))

private def edge4 : Form :=
  (.add (.add (.add (.scale (1/9) (.input 0)) (.scale (-5/27) (.input 1))) (.scale (-2/3) (.input 6))) (.scale (5/54) (.input 7)))

private def edge9 : Form :=
  (.add (.add (.add (.scale (-1/81) (.input 0)) (.scale (-5/81) (.input 1))) (.scale (2/27) (.input 6))) (.scale (5/162) (.input 7)))

theorem intermediate_zero (x : ℕ → K) (h : intermediate x) (hl : ell x≠0) :
    x 0=0 ∧ x 1=0 ∧ x 5=0 ∧ x 6=0 ∧ x 7=0 ∧ x 13=0 := by
  have h0 := h 0
  rw [Form.literal x edge0 (common 0) (by decide +kernel)] at h0
  norm_num [edge0,Form.eval] at h0
  have h1 := h 1
  rw [Form.literal x edge1 (common 1) (by decide +kernel)] at h1
  norm_num [edge1,Form.eval] at h1
  have h2 := h 2
  rw [Form.literal x edge2 (common 2) (by decide +kernel)] at h2
  norm_num [edge2,Form.eval] at h2
  have h3 := h 3
  rw [Form.literal x edge3 (common 3) (by decide +kernel)] at h3
  norm_num [edge3,Form.eval] at h3
  have h4 := h 4
  rw [Form.literal x edge4 (common 4) (by decide +kernel)] at h4
  norm_num [edge4,Form.eval] at h4
  have h9 := h 9
  rw [Form.literal x edge9 (common 9) (by decide +kernel)] at h9
  norm_num [edge9,Form.eval] at h9

  have hp : x 7=4*x 5/3 := by linear_combination -2*h0
  have hb : x 1=x 0 := by linear_combination -h2/8
  rw [hp,hb] at h4 h9
  have ha : x 0=2*x 5/3 := by linear_combination -27*(h4+9*h9)/20
  rw [hb,hp,ha] at h1 h3
  have he : x 5=0 := by
    apply sq_eq_zero_iff.mp
    linear_combination 9*(h1+h3)/286
  rw [he] at hp ha h1
  rw [ha,he] at h4
  have hw : ell x*x 13=0 := by unfold ell;linear_combination h1
  exact ⟨by simpa using ha,by rw [hb];simpa using ha,he,
    by linear_combination -3*h4/2,by simpa using hp,(mul_eq_zero.mp hw).resolve_left hl⟩

#print axioms first_infinity
#print axioms first_closed
#print axioms intermediate_zero
end
end MF25.ReflectionSixthPacket.Boundary
