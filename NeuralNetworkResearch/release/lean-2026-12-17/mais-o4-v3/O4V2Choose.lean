import O4V2Recovery

/-! A single finite ordered-root program per coordinate of the reduced chart.
All coefficients are rational and the prefix is explicit.  Future values of
the tuple are not inputs: their places are padded with zeros.  The test is
proved equivalent to the slackened, enlarged-ball recovery predicate. -/
open scoped Classical BigOperators Topology
open Set Filter MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.V2.Recover
noncomputable section
open Physical QR Rank O4FirstCap Select
variable {n m d : ℕ} {q h y : ℝ}
abbrev Info (n m : ℕ) := Coord n m ⊕ Inputs
abbrev Vars (n m : ℕ) := Coord n m ⊕ Option (Info n m)

def chart : Select.V n m → E (Vars n m)
  | .inl (i,j) => if t : i.val ≤ j.val then .var (.inl (.inl ⟨(i,j),t⟩)) else 0
  | .inr j => .var (.inl (.inr j))

theorem chart_val (x : Option (Info n m) → ℝ) (u : V n m) :
    E.val (Sum.elim u x) ∘ chart = pack (ofChart u).1 (ofChart u).2 := by
  funext z
  rcases z with ⟨i,j⟩|j
  · by_cases t : i.val ≤ j.val <;> simp [chart,ofChart,pack,t]
  · simp [chart,ofChart,pack]

def rad {ι : Type} (q : E ι) (v : Select.V n m → E ι) : E ι :=
  let w : E ι := E.nat 16 * E.nat m / E.nat 3
  1 + w + E.nat m * (1+w).power 2 -
    q.power 2 * (E.total (fun i => E.total fun r => (v (.inl (r,i))).power 2) +
      E.total fun i => (v (.inr i)).power 2)

theorem rad_val {ι : Type} (x : ι → ℝ) (q : E ι) (v : Select.V n m → E ι) :
    E.val x (rad q v) = radius (E.val x q) (Select.matrix (E.val x ∘ v)) (bias (E.val x ∘ v)) := by
  simp [rad,radius,Select.matrix,bias]

variable (e : Coord n m ≃ Fin d) (i : Coord n m)
def prefixData (x : V n m) (q h y : ℝ) : Info n m → ℝ :=
  Sum.elim (fun j => if (e j).val < (e i).val then x j else 0) (input q h y)

def part : Formula (Option (Info n m)) := someTuple (A:=Coord n m) <|
  let Q : E (Vars n m) := .var (.inr (some (.inr (some false))))
  let H : E (Vars n m) := .var (.inr (some (.inr (some true))))
  let Y : E (Vars n m) := .var (.inr (some (.inr none)))
  .and (.and (.and (E.le 0 (rad Q chart)) (squared H chart)) ((program (1-Q) chart).le Y))
    (.and (.allFinite fun j : Coord n m => if (e j).val < (e i).val then
      E.eq (.var (.inl j)) (.var (.inr (some (.inl j)))) else .constant true)
      (E.le (.var (.inl i)) (.var (.inr none))))

def test := (part e i).eliminate

theorem correct (x : V n m) (a : ℝ) (hq : 0 < q) (hq' : q < 1) (hh : 0 ≤ h) :
    (test e i).run (fun j => Option.elim j a (prefixData e i x q h y)) = true ↔
      bound e i x q h y a := by
  let p := fun j => Option.elim j a (prefixData e i x q h y)
  rw [test,Formula.eliminate_correct,part,someTuple_iff,bound]
  apply exists_congr
  intro w
  let z := Sum.elim w p
  let Q : E (Vars n m) := .var (.inr (some (.inr (some false))))
  let H : E (Vars n m) := .var (.inr (some (.inr (some true))))
  let Y : E (Vars n m) := .var (.inr (some (.inr none)))
  have hQ : E.val z Q = q := E.val_var _ _
  have hH : E.val z H = h := E.val_var _ _
  have hY : E.val z Y = y := E.val_var _ _
  have hS : E.val z (1-Q) = 1-q := by rw [E.val_sub,E.val_one,hQ]
  have hs := (sub_nonneg.mpr hq'.le).trans_eq hS.symm
  have hu := hS.trans_le (sub_le_self (1:ℝ) hq.le)
  have hg := hh.trans_eq hH.symm
  have he : E.val z ∘ chart = pack (ofChart w).1 (ofChart w).2 := chart_val p w
  dsimp only
  simp only [Formula.Holds,E.le_iff,Formula.holds_allFinite]
  rw [squared_iff z hg,program_correct z hs hu,rad_val,E.val_zero,he,hQ,hS,hH,hY]
  simp only [physical,mem_inter_iff,mem_setOf_eq,F_iff _ hh,E.val_var]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  unfold fixes
  apply forall_congr'
  intro j
  by_cases hj : (e j).val < (e i).val
  · have hj' : e j < e i := hj
    simp [hj,hj',prefixData]
  · simp [hj,Formula.Holds]

def M (m : ℕ) (q : ℝ) := Real.sqrt ((1+16*(m:ℝ)/3 + (m:ℝ)*(1+16*m/3)^2)/q^2)

theorem bounded (w : V n m) (hq : 0 < q) (hw : 0 ≤ R q (ofChart w)) :
    w i ∈ Icc (-M m q) (M m q) := by
  let p := ofChart w
  have ha : (∑ j, ∑ r, (p.1 r j)^2) + ∑ j, (p.2 j)^2 ≤
      (1+16*(m:ℝ)/3 + (m:ℝ)*(1+16*m/3)^2)/q^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
    rw [mul_comm]
    exact sub_nonneg.mp hw
  rw [mem_Icc,← abs_le]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,← to_of w]
  apply le_trans _ ha
  rcases i with ⟨⟨r,j⟩,h⟩|j
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_trans (Finset.single_le_sum (f:=fun k => (p.1 k j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r)) (Finset.single_le_sum
      (f:=fun j => ∑ r, (p.1 r j)^2) (fun _ _ => by positivity) (Finset.mem_univ j))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact Finset.single_le_sum (f:=fun k => (p.2 k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem ordered_coordinate (hn : 0 < n) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1)
    (hh : h ∈ Icc (0:ℝ) 1) :
    let L := frontier m n (1-q) (Real.sqrt h)
    ∃ w : V n m, optimum (n:=n) (m:=m) (1-q) (Real.sqrt h) (ofChart w).1 (ofChart w).2 ∧
      ∀ j, IsLeast (↑(accepted (test e j) (prefixData e j w q h L) (-M m q) (M m q)) : Set ℝ) (w j) := by
  intro L
  obtain ⟨w,hw,he⟩ := recover e hn hm hq hq' hh
  refine ⟨w,hw,fun j => ?_⟩
  apply least_grid
  have hi := he j
  simp_rw [← limit e j w _ hn hq hq'] at hi
  have hp : w j ∈ Icc (-M m q) (M m q) := by
    obtain ⟨v,hv,hfix,hvw⟩ := hi.1
    have ht : w j ≤ v j := hi.2 ⟨v,hv,hfix,le_rfl⟩
    exact (hvw.antisymm ht) ▸ bounded j v hq hv.1.1
  simp_rw [correct e j w _ hq hq' hh.1]
  exact ⟨⟨hp,hi.1⟩,fun _ h => hi.2 h.2⟩

#print axioms correct
#print axioms ordered_coordinate
end
end MAIS.O4.V2.Recover
