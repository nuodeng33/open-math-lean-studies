module

public import RankCompetition.TR05.FanNormalize
public import RankCompetition.TR05.FanGlue

/-!
Read the original first group along the pivot and its singleton
rows. Those rows realize arbitrary normalized coefficient vectors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable [Fintype I] (C : Chart K Q) (E : Chart M R) (H : Labels I)

def Complete := H.s = (univ.erase H.a).erase H.b
def loc (j : Option M) : R := j.elim E.pivot E.site
def columns (g : Coeff (Option M) I) : X I M :=
  fun i u => normalize H g none (some u) i

def change (y v : X I M) (t : I → ℝ) (j : Option M) (i : I) :=
  if i = H.a then E.head H y v t (loc E j) else
    if i = H.b then E.der (y H.b) (v H.b) (loc E j)
    else E.coeff y v t i (loc E j)

variable {C H E}

omit [Fintype I] in
theorem origin_change (E : Chart M R) (H : Labels I) (y v : X I M) (t : I → ℝ) :
    change E H y v t none H.b = 0 := by
  simp [change,H.ne.symm,loc]

omit [Fintype I] in
theorem read_a (E : Chart M R) (H : Labels I) (g : Coeff (Option M) I)
    (hg : ∀ i, g none i ≠ 0) (j : Option M) :
    normalize H g none j H.a =
      E.der (columns H g H.b) (columns H g H.a) (loc E j) := by
  cases j
  · simp [normalize,loc,div_mul_cancel₀ _ (hg _)]
  simp [columns,loc]

omit [Fintype I] in
theorem read_val (E : Chart M R) (H : Labels I) (g : Coeff (Option M) I)
    (hg : ∀ i, g none i ≠ 0) {i : I} (hi : i ≠ H.a) (j : Option M) :
    normalize H g none j i = E.val (columns H g i) (loc E j) := by
  cases j
  · simp [normalize,loc,hi,div_self (hg _)]
  simp [columns,loc]

theorem read (hc : Complete H) (g : Coeff (Option M) I)
    (hg : ∀ i, g none i ≠ 0) (x z : X I K) (v : X I M) (t : I → ℝ)
    (hr : E.Silent C H (columns H g) v x z t) (j : Option M) :
    row C H x z (normalize H g none j) (change E H (columns H g) v t j) = 0 := by
  have hb : H.b ∈ univ.erase H.a := mem_erase.mpr ⟨H.ne.symm,mem_univ _⟩
  rw [row,← add_sum_erase _ _ (mem_univ H.a),← add_sum_erase _ _ hb,← hc]
  have hj := hr (loc E j)
  unfold Chart.Relation at hj
  have hs :
      ∀ i ∈ H.s, change E H (columns H g) v t j i • ray C H x i +
          normalize H g none j i • move C H x i z =
        E.coeff (columns H g) v t i (loc E j) • C.val (x i) +
          E.val (columns H g i) (loc E j) • C.der (x i) (z i) := by
    intro i hi
    have ha := ne_of_mem_of_not_mem hi H.ha
    have hb' := ne_of_mem_of_not_mem hi H.hb
    rw [read_val E H g hg ha j]
    simp [change,ray,move_apply,ha,hb']
  rw [sum_congr rfl hs,sum_add_distrib,read_a E H g hg j,read_val E H g hg H.ne.symm j]
  simp only [change,ray,move_apply,H.ne.symm,ite_false,ite_true]
  exact Eq.trans (by abel) hj

end RankCompetition.TR05.Fan
