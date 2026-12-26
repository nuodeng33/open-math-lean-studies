import RankCompetition.TR05.Twist

/-!
Polynomial division by the distinguished coordinate is performed by an
ordered product identity. No higher-order genericity is assumed.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}

def move (x : Space p r) (a : Fin r) (j : Fin d) (l : Fin (n j)) : ℝ :=
  if h : l = p j then 0 else x ⟨a,some ⟨j,⟨l,h⟩⟩⟩

abbrev base (x : Space p r) (b : Fin r) := factor (anchors p r) x b

def jet (a b : Fin r) (x : Space p r) : Tensor n ℝ :=
  WithLp.toLp 2 fun q => ∑ j : Fin d, move x a j (q j) *
    (∏ k : Fin d with k < j, (base x b k (q k) + x (time p a)*move x a k (q k))) *
    (∏ k : Fin d with j < k, base x b k (q k))

def leg (a b : Fin r) (x : Space p r) (k : Fin r) : Tensor n ℝ :=
  if k=a then jet a b x else summands (anchors p r) x k

def total (a b : Fin r) (x : Space p r) : Tensor n ℝ := ∑ k, leg a b x k

theorem smooth_move (a : Fin r) (j : Fin d) (l : Fin (n j)) :
    ContDiff ℝ 1 (fun x : Space p r => move x a j l) := by
  unfold move;split_ifs <;> fun_prop

theorem smooth_base (b : Fin r) (j : Fin d) (l : Fin (n j)) :
    ContDiff ℝ 1 (fun x : Space p r => base x b j l) := by
  unfold base factor;split_ifs <;> fun_prop

theorem smooth_jet (a b : Fin r) :
    ContDiff ℝ 1 (jet (p:=p) a b) := by
  apply (contDiff_piLp 2).mpr
  intro q
  simp only [jet,WithLp.ofLp_toLp]
  apply ContDiff.sum
  intro j _
  refine ((smooth_move a j (q j)).mul ?_).mul ?_
  · apply contDiff_prod
    intro k _
    exact (smooth_base b k _).add
      ((contDiff_piLp_apply 2 (i:=time p a)).mul (smooth_move a k _))
  · apply contDiff_prod
    intro k _
    exact smooth_base b k _

theorem smooth_total (a b : Fin r) :
    ContDiff ℝ 1 (total (p:=p) a b) := by
  unfold total
  apply ContDiff.sum
  intro k _
  unfold leg
  split_ifs
  · exact smooth_jet a b
  apply (contDiff_piLp 2).mpr
  intro q
  change ContDiff ℝ 1 (fun x : Space p r => x (time p k) * ∏ i, base x k i (q i))
  apply (contDiff_piLp_apply 2 (i:=time p k)).mul
  apply contDiff_prod
  intro l _
  exact smooth_base k l _

theorem twist_base_a (x : Space p r) (a b : Fin r) (j : Fin d) (l : Fin (n j)) :
    base (twist a b x) a j l = base x b j l + x (time p a) * move x a j l := by
  by_cases h : l=p j <;> simp [base,move,factor,anchors,h,twist,time]

theorem twist_base_other (x : Space p r) (a b k : Fin r) (hk : k ≠ a)
    (j : Fin d) (l : Fin (n j)) :
    base (twist a b x) k j l = base x k j l := by
  by_cases h : l=p j <;> simp [base,factor,anchors,h,twist,hk]

theorem total_eq (hab : a ≠ b) {x : Space p r} (ht : x (time p a) ≠ 0) :
    total a b x = sum (anchors p r) (twist a b x) := by
  let L := summands (anchors p r) (twist a b x)
  have hpair : leg a b x a + leg a b x b = L a + L b := by
    ext q
    let u := fun j => base x b j (q j)
    let w := fun j => move x a j (q j)
    have hprod : ∏ j, (u j + x (time p a) * w j) =
        (∏ j, u j) + x (time p a) * jet a b x q := by
      rw [Finset.prod_add_ordered (f := u) (g:=fun j => x (time p a) * w j)]
      unfold jet
      simp only [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [mul_assoc,u,w]
    have h₀ : twist a b x (time p b) = x (time p b) - (x (time p a))⁻¹ := by
      simp [twist,time,Ne.symm hab]
    simp only [leg,ite_true,ite_eq_right (Ne.symm hab)]
    change jet a b x q + x (time p b) * (∏ j, u j) =
      twist a b x (time p a) * (∏ j, base (twist a b x) a j (q j)) +
      twist a b x (time p b) * (∏ j, base (twist a b x) b j (q j))
    simp only [time_twist,h₀,twist_base_a,twist_base_other x a b b (Ne.symm hab)]
    unfold u w at hprod
    rw [hprod]
    unfold u
    field_simp
    ring
  have hrest : ∀ k ∈ (Finset.univ.erase a).erase b, leg a b x k = L k := by
    intro k hk
    obtain ⟨hkb,hk⟩ := Finset.mem_erase.mp hk
    have hka := (Finset.mem_erase.mp hk).1
    have hfac : base (twist a b x) k = base x k :=
      funext fun j => funext fun l => twist_base_other x a b k hka j l
    have ht' : twist a b x (time p k) = x (time p k) := by simp [twist,time,hka,hkb]
    rw [leg,ite_eq_right hka]
    change x (time p k) • NLA.TR06.pureTensor (base x k) =
      twist a b x (time p k) • NLA.TR06.pureTensor (base (twist a b x) k)
    rw [hfac,ht']
  change ∑ k, leg a b x k = ∑ k, L k
  have hbm : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ _⟩
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ a),←Finset.add_sum_erase _ L (Finset.mem_univ a),
    ←Finset.add_sum_erase _ _ hbm,←Finset.add_sum_erase _ L hbm,
    ←add_assoc,←add_assoc,hpair,Finset.sum_congr rfl hrest]

/-- Exactly one tangent summand and r−1 ordinary contributions, including
the free amplitude of the base point. -/
def boundary (a b : Fin r) (x : Space p r) : Tensor n ℝ :=
  ∑ k, if k=a then OuterVariation (base x b) (move x a) else summands (anchors p r) x k

theorem jet_zero {x : Space p r} (ht : x (time p a) = 0) :
    jet a b x = OuterVariation (base x b) (move x a) := by
  ext q
  simp only [jet,OuterVariation,ht, zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,←Finset.mul_prod_erase Finset.univ
    (fun k => if k=j then move x a k (q k) else base x b k (q k)) (Finset.mem_univ j)]
  simp only [ite_true]
  congr 1
  let s := (Finset.univ : Finset (Fin d)).erase j
  have h₁ : s.filter (fun k => k < j) = Finset.univ.filter (fun k => k < j) := by
    ext k
    simp [s]
    exact fun hk => ne_of_lt hk
  have h₂ : s.filter (fun k => ¬ k < j) = Finset.univ.filter (fun k => j < k) := by
    ext k
    simp [s]
    omega
  rw [←h₁, ←h₂, Finset.prod_filter_mul_prod_filter_not]
  refine Finset.prod_congr rfl ?_
  intro k hk
  simp [(Finset.mem_erase.mp hk).1]

theorem total_zero {x : Space p r} (ht : x (time p a) = 0) :
    total a b x = boundary a b x := by
  unfold total leg boundary
  rw [jet_zero ht]

end Pair
end RankCompetition.TR05
