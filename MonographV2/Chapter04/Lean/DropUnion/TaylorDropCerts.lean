module

public import MatrixCertificates.Degree31BoundaryCube
public import DropUnion.TaylorDropDataA
public import DropUnion.TaylorDropDataC

/-! DROP-FLAG §1:
Unified dyadic root + `7 × 7` low Taylor identity-echelon basis existence around `X³² + X³¹`
for all three 6-product histories `.square16` (A), `.product20` (B), and `.product24` (C). -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial MatrixCertificates.Dyadic Cubic32
set_option maxRecDepth 48000
set_option maxHeartbeats 1500000

open Degree30 (padd pscale pmul)
def r7MatB : List (List ℤ) := [[1208925819614629174706176,0,0,0,0,0,0],[0,1208925819614629174706176,0,0,0,0,0],[0,0,1208925819614629174706176,374176404269045748072448,(-51494417016500363722752),(-2315714647219250573344768),(-1071010227662093547470848)],[0,0,0,846933139581884652584960,1103059177166893626687488,34325728896482042462601216,15474604497117426678235136],[0,0,0,(-282340411893054231805952),35292551486631778975744,159192075634947555334291456,71561131450939314435784704],[0,0,0,(-16876190424622944195969024),2109523803077868024496128,117324483921199698945245184,60948456140576228194123776],[0,0,0,31221439222271426368110592,(-3902679902783928296013824),(-379664286300180848652058624),(-242868012298353421311803392)]]
def r7numB (i j : Fin 7) : ℤ := (r7MatB[i.val]?.getD [])[j.val]?.getD 0
def lb7B : ℤ := 705963032484878243521
def rb7B : ℤ := 657656417723589624627986432
def b7maxB : ℤ := 2756036115488319404072865
private def pValB (k : Fin 35) : I := (inputJet Boundary31.box k).val
private def a_IB : List I := [I.mk 0 0,I.mk 0 0,I.mk 1208925819614629174706176 1208925819614629174706176]
private def b_IB : List I := [I.mk 0 0,I.mk 0 0,I.mk 4722357475670390472704 4722375490068899954688,I.mk 151115583336640570982400 151115871567016722694144,I.mk 1208925819614629174706176 1208925819614629174706176]
private def c_IB : List I := [I.mk 0 0,I.mk 0 0,I.mk (-32251811353113258462) (-32244756250482737042),I.mk 14292459960779968218248 14292755687202664858410,I.mk (-298453226541733829876459) (-298452841184262500234001),I.mk 21159835881714518395951 21160777134036638829026,I.mk (-26446024287179026424123) (-26445339740035666108731),I.mk 302231166673281141964800 302231743134033445388288,I.mk 1208925819614629174706176 1208925819614629174706176]
private def d_IB : List I := [I.mk 0 0,I.mk 0 0,I.mk 33072420579007680877322 33072526625650985320974,I.mk (-100148915310089629651517) (-100148641888372429518822),I.mk 84887950210273881853672 84888401539611006434157,I.mk 20869362487181841382049 20870765379565140529444,I.mk (-46864439174551268067545) (-46862999056492319604075),I.mk (-653135233261055357301337) (-653133320644556041773647),I.mk (-2756036115488319404072865) (-2756035069578883531429891),I.mk 93783427078257523237056 93784918670249206857822,I.mk (-185117118727214344982371) (-185115983820108247617379),I.mk 453346750009921712947200 453347614701050168082432,I.mk 1208925819614629174706176 1208925819614629174706176]
private def e_IB : List I := [I.mk 0 0,I.mk 0 0,I.mk 3259834413442123538173 3259865830029574009995,I.mk (-11292855572423809878681) (-11292762938239985269348),I.mk 10391634559641823781808 10391797370910703394281,I.mk 11472130741746598873159 11472460647453624603514,I.mk (-25570790008159859079485) (-25570204926027004443193),I.mk 14478567813549279251302 14479408042655720664737,I.mk (-4556071166791929062276) (-4555024329331116439828),I.mk (-1986683684020458201640) (-1985109950027790652748),I.mk 22742187343117715264464 22743865502293368832712,I.mk (-50796836170012047776261) (-50794417042261656231114),I.mk (-98555315391862609297936) (-98551909569710814378236),I.mk (-24967816953781898238963) (-24962635391590622362992),I.mk 48788176109193453591237 48792786123103048138640,I.mk (-263324452393951183959565) (-263319866716865438479885),I.mk (-655579388034870472158460) (-655576464937127127286914),I.mk 58746670577280606008724 58749751039425727385854,I.mk (-98226563598200920846494) (-98224311798387235598494),I.mk 755577916683202854912000 755579357835083613470720,I.mk 1208925819614629174706176 1208925819614629174706176]
private theorem giB_a : pmul ([0, 1] : List I) [0, 1] = a_IB := by decide +kernel
private theorem giB_b : pmul (padd a_IB (pscale (pValB 0) [0, 1])) (padd a_IB (pscale (pValB 1) [0, 1])) = b_IB := by decide +kernel
private theorem giB_c : pmul (padd (padd b_IB (pscale (pValB 2) [0, 1])) (pscale (pValB 3) a_IB)) (padd (padd b_IB (pscale (pValB 4) [0, 1])) (pscale (pValB 5) a_IB)) = c_IB := by decide +kernel
private theorem giB_d : pmul (padd (padd b_IB (pscale (pValB 6) [0, 1])) (pscale (pValB 7) a_IB)) (padd (padd (padd c_IB (pscale (pValB 8) [0, 1])) (pscale (pValB 9) a_IB)) (pscale (pValB 10) b_IB)) = d_IB := by decide +kernel
private theorem giB_e : pmul (padd (padd (padd c_IB (pscale (pValB 11) [0, 1])) (pscale (pValB 12) a_IB)) (pscale (pValB 13) b_IB)) (padd (padd (padd (padd d_IB (pscale (pValB 14) [0, 1])) (pscale (pValB 15) a_IB)) (pscale (pValB 16) b_IB)) (pscale (pValB 17) c_IB)) = e_IB := by decide +kernel
private def b7ListB (j : Fin 7) : List I := ([[1], [0, 1], a_IB, b_IB, c_IB, d_IB, e_IB])[j.val]?.getD []
private lemma b7EntryB_eq (j : Fin 7) (k : ℕ) : basis7EntryShape .product20 pValB j k = (b7ListB j)[k]?.getD 0 := by
  unfold basis7EntryShape basis8ListShape; dsimp only []
  fin_cases j
  · rfl
  · rfl
  · dsimp [b7ListB]; rw [giB_a]; rfl
  · dsimp [b7ListB]; rw [giB_a, giB_b]; rfl
  · dsimp [b7ListB]; rw [giB_a, giB_b, giB_c]; rfl
  · dsimp [b7ListB]; rw [giB_a, giB_b, giB_c, giB_d]; rfl
  · dsimp [b7ListB]; rw [giB_a, giB_b, giB_c, giB_d, giB_e]; rfl
private def J7FastB : RI 7 := fun i j => (b7ListB j)[i.val]?.getD 0
private lemma J7BoxB_eq : J7Box .product20 Boundary31.box = J7FastB := by
  funext i j; exact b7EntryB_eq j i.val
private theorem bounds7B_fast :
    (∀ i : Fin 7, rowBound (errI (fun k j => I.point (r7numB k j)) J7FastB i) ≤ lb7B) ∧
    (∀ i : Fin 7, rowBound (fun j => I.point (r7numB i j)) ≤ rb7B) ∧
    (∀ j : Fin 7, ∀ k : Fin 33, ((b7ListB j)[k.val]?.getD 0).bound ≤ b7maxB) := by decide +kernel
theorem bounds7B_ok :
    (∀ i : Fin 7, rowBound (errI (fun k j => I.point (r7numB k j)) (J7Box .product20 Boundary31.box) i) ≤ lb7B) ∧
    (∀ i : Fin 7, rowBound (fun j => I.point (r7numB i j)) ≤ rb7B) ∧
    (∀ j : Fin 7, ∀ k : Fin 33, (basis7EntryShape .product20 (fun r => (inputJet Boundary31.box r).val) j k.val).bound ≤ b7maxB) := by
  refine ⟨?_, bounds7B_fast.2.1, fun j k => ?_⟩
  · rw [J7BoxB_eq]; exact bounds7B_fast.1
  · change (basis7EntryShape .product20 pValB j k.val).bound ≤ b7maxB; rw [b7EntryB_eq]; exact bounds7B_fast.2.2 j k
private lemma center_B_eq (i : Fin 33) :
    chartShape .product20 (cp Boundary31.box) i = Boundary31.fc i := by
  unfold chartShape
  have hlist : chartListShape .product20 (cp Boundary31.box) = chartList (cp Boundary31.box) := rfl
  rw [hlist, Boundary31.centerList, List.getElem?_ofFn]
  simp [i.isLt]

private lemma jac_B_eq (i : Fin 33) :
    (chartShape .product20 (inputJet Boundary31.box) i).slope = Boundary31.ji i := by
  have hch : chartShape .product20 (inputJet Boundary31.box) i =
      chart (inputJet Boundary31.box) i := rfl
  rw [hch]
  funext j
  have hchk : Boundary31.Cell j := by
    fin_cases j
    · exact Boundary31.cell0
    · exact Boundary31.cell1
    · exact Boundary31.cell2
    · exact Boundary31.cell3
    · exact Boundary31.cell4
    · exact Boundary31.cell5
    · exact Boundary31.cell6
    · exact Boundary31.cell7
    · exact Boundary31.cell8
    · exact Boundary31.cell9
    · exact Boundary31.cell10
    · exact Boundary31.cell11
    · exact Boundary31.cell12
    · exact Boundary31.cell13
    · exact Boundary31.cell14
    · exact Boundary31.cell15
    · exact Boundary31.cell16
    · exact Boundary31.cell17
    · exact Boundary31.cell18
    · exact Boundary31.cell19
    · exact Boundary31.cell20
    · exact Boundary31.cell21
    · exact Boundary31.cell22
    · exact Boundary31.cell23
    · exact Boundary31.cell24
    · exact Boundary31.cell25
    · exact Boundary31.cell26
    · exact Boundary31.cell27
    · exact Boundary31.cell28
    · exact Boundary31.cell29
    · exact Boundary31.cell30
    · exact Boundary31.cell31
    · exact Boundary31.cell32
  have h := congrArg (fun l : List I => l[i.val]?.getD 0) hchk.1
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some] at h
  unfold chart
  cases hx : (chartList (inputJet Boundary31.box))[i.val]? <;> simpa [hx] using! h

private lemma bounds33_B_ok :
    (∀ i : Fin 33, rowBound (errI (fun k j => I.point (Boundary31.r k j)) Boundary31.ji i) ≤ Boundary31.lb) ∧
    (∀ i : Fin 33, (dotI (fun j => I.point (Boundary31.r i j))
      (fun j => Boundary31.fc j + -(I.point (Boundary31.target j)))).bound ≤ Boundary31.eb) ∧
    (∀ i : Fin 33, rowBound (fun j => I.point (Boundary31.r i j)) ≤ Boundary31.rb) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact Boundary31.cell0.2.1
    · exact Boundary31.cell1.2.1
    · exact Boundary31.cell2.2.1
    · exact Boundary31.cell3.2.1
    · exact Boundary31.cell4.2.1
    · exact Boundary31.cell5.2.1
    · exact Boundary31.cell6.2.1
    · exact Boundary31.cell7.2.1
    · exact Boundary31.cell8.2.1
    · exact Boundary31.cell9.2.1
    · exact Boundary31.cell10.2.1
    · exact Boundary31.cell11.2.1
    · exact Boundary31.cell12.2.1
    · exact Boundary31.cell13.2.1
    · exact Boundary31.cell14.2.1
    · exact Boundary31.cell15.2.1
    · exact Boundary31.cell16.2.1
    · exact Boundary31.cell17.2.1
    · exact Boundary31.cell18.2.1
    · exact Boundary31.cell19.2.1
    · exact Boundary31.cell20.2.1
    · exact Boundary31.cell21.2.1
    · exact Boundary31.cell22.2.1
    · exact Boundary31.cell23.2.1
    · exact Boundary31.cell24.2.1
    · exact Boundary31.cell25.2.1
    · exact Boundary31.cell26.2.1
    · exact Boundary31.cell27.2.1
    · exact Boundary31.cell28.2.1
    · exact Boundary31.cell29.2.1
    · exact Boundary31.cell30.2.1
    · exact Boundary31.cell31.2.1
    · exact Boundary31.cell32.2.1
  · fin_cases i
    · exact Boundary31.cell0.2.2.1
    · exact Boundary31.cell1.2.2.1
    · exact Boundary31.cell2.2.2.1
    · exact Boundary31.cell3.2.2.1
    · exact Boundary31.cell4.2.2.1
    · exact Boundary31.cell5.2.2.1
    · exact Boundary31.cell6.2.2.1
    · exact Boundary31.cell7.2.2.1
    · exact Boundary31.cell8.2.2.1
    · exact Boundary31.cell9.2.2.1
    · exact Boundary31.cell10.2.2.1
    · exact Boundary31.cell11.2.2.1
    · exact Boundary31.cell12.2.2.1
    · exact Boundary31.cell13.2.2.1
    · exact Boundary31.cell14.2.2.1
    · exact Boundary31.cell15.2.2.1
    · exact Boundary31.cell16.2.2.1
    · exact Boundary31.cell17.2.2.1
    · exact Boundary31.cell18.2.2.1
    · exact Boundary31.cell19.2.2.1
    · exact Boundary31.cell20.2.2.1
    · exact Boundary31.cell21.2.2.1
    · exact Boundary31.cell22.2.2.1
    · exact Boundary31.cell23.2.2.1
    · exact Boundary31.cell24.2.2.1
    · exact Boundary31.cell25.2.2.1
    · exact Boundary31.cell26.2.2.1
    · exact Boundary31.cell27.2.2.1
    · exact Boundary31.cell28.2.2.1
    · exact Boundary31.cell29.2.2.1
    · exact Boundary31.cell30.2.2.1
    · exact Boundary31.cell31.2.2.1
    · exact Boundary31.cell32.2.2.1
  · fin_cases i
    · exact Boundary31.cell0.2.2.2
    · exact Boundary31.cell1.2.2.2
    · exact Boundary31.cell2.2.2.2
    · exact Boundary31.cell3.2.2.2
    · exact Boundary31.cell4.2.2.2
    · exact Boundary31.cell5.2.2.2
    · exact Boundary31.cell6.2.2.2
    · exact Boundary31.cell7.2.2.2
    · exact Boundary31.cell8.2.2.2
    · exact Boundary31.cell9.2.2.2
    · exact Boundary31.cell10.2.2.2
    · exact Boundary31.cell11.2.2.2
    · exact Boundary31.cell12.2.2.2
    · exact Boundary31.cell13.2.2.2
    · exact Boundary31.cell14.2.2.2
    · exact Boundary31.cell15.2.2.2
    · exact Boundary31.cell16.2.2.2
    · exact Boundary31.cell17.2.2.2
    · exact Boundary31.cell18.2.2.2
    · exact Boundary31.cell19.2.2.2
    · exact Boundary31.cell20.2.2.2
    · exact Boundary31.cell21.2.2.2
    · exact Boundary31.cell22.2.2.2
    · exact Boundary31.cell23.2.2.2
    · exact Boundary31.cell24.2.2.2
    · exact Boundary31.cell25.2.2.2
    · exact Boundary31.cell26.2.2.2
    · exact Boundary31.cell27.2.2.2
    · exact Boundary31.cell28.2.2.2
    · exact Boundary31.cell29.2.2.2
    · exact Boundary31.cell30.2.2.2
    · exact Boundary31.cell31.2.2.2
    · exact Boundary31.cell32.2.2.2

/-- **Master `DROP-FLAG` §1 Neighborhood & Low-Taylor Certificate**:
For every 6-product shape `s ∈ {.square16, .product20, .product24}`, there exist `δ > 0` and
`M ≥ 0` such that every degree-`≤ 32` polynomial `q` within `δ` of `X³² + X³¹` in all 33
coefficients has a 6-product parameter vector `p : Fin 35 → ℝ` realizing `q` whose 8-space
contains 7 identity-echelon polynomials `U_0, …, U_6` with uniformly `M`-bounded coefficients. -/
theorem six_products_taylor_near_X32_add_X31 (s : Rank32.Shape) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧
      ∀ q : ℝ[X], q.natDegree ≤ 32 →
        (∀ i : Fin 33, |(X ^ 32 + X ^ 31 : ℝ[X]).coeff i.val - q.coeff i.val| ≤ δ) →
        ∃ p : Fin 35 → ℝ,
          Rank32.wire s (fun j => C (p j)) X = q ∧
          ∃ U : Fin 7 → ℝ[X],
            (∀ m : Fin 7, U m ∈ Submodule.span ℝ (Set.range (wirePolyBasis35 s p))) ∧
            (∀ m : Fin 7, HasCap 32 (U m)) ∧
            (∀ m i : Fin 7, (U m).coeff i.val = if i = m then 1 else 0) ∧
            (∀ m : Fin 7, ∀ k : Fin 33, |(U m).coeff k.val| ≤ M) := by
  cases s with
  | square16 =>
    let δ : ℝ := Cubic32.scaled TaylorA.eta
    let M : ℝ := 7 * ((TaylorA.rb7 : ℝ) / ((scale - TaylorA.lb7 : ℤ) : ℝ)) *
      ((TaylorA.b7max : ℝ) / (scale : ℝ))
    have hδ : 0 < δ := div_pos (by norm_num [TaylorA.eta]) I.scale_pos
    have h0_dom : (0 : V 33) ∈ Cubic32.domain TaylorA.box := by
      intro j; simp [Cubic32.scaled]; exact div_nonneg (by norm_num [TaylorA.box]) I.scale_pos.le
    have hM0 := (low_taylor7_basis_on_box .square16 TaylorA.box TaylorA.r7num
      TaylorA.lb7 TaylorA.rb7 TaylorA.b7max
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      TaylorA.bounds7_ok.1 TaylorA.bounds7_ok.2.1 TaylorA.bounds7_ok.2.2 h0_dom).1
    refine ⟨δ, M, hδ, hM0, fun q hdeg hnear => ?_⟩
    have hnear' : ∀ i : Fin 33, |Cubic32.scaled (TaylorA.target i) - q.coeff i.val| ≤
        Cubic32.scaled TaylorA.eta := by
      intro i
      have ht : Cubic32.scaled (TaylorA.target i) = (X ^ 32 + X ^ 31 : ℝ[X]).coeff i.val :=
        (Boundary31.target_coeff i).symm
      rw [ht]
      exact hnear i
    obtain ⟨w, hw, hwire⟩ := exists_wire_param_in_box .square16 TaylorA.box TaylorA.target
      TaylorA.eta TaylorA.eb TaylorA.rb TaylorA.lb TaylorA.rnum TaylorA.fc TaylorA.ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (center_eq_of_list .square16 TaylorA.box TaylorA.fc TaylorA.center_list_eq)
      (fastJet_slope_eq .square16 TaylorA.box TaylorA.ji TaylorA.fastJet_slopes_eq)
      TaylorA.bounds33_ok.1 TaylorA.bounds33_ok.2.1 TaylorA.bounds33_ok.2.2 q hdeg hnear'
    obtain ⟨_, U, hU⟩ := low_taylor7_basis_on_box .square16 TaylorA.box TaylorA.r7num
      TaylorA.lb7 TaylorA.rb7 TaylorA.b7max
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      TaylorA.bounds7_ok.1 TaylorA.bounds7_ok.2.1 TaylorA.bounds7_ok.2.2 hw
    exact ⟨Cubic32.par TaylorA.box w, hwire, U, hU⟩
  | product20 =>
    let δ : ℝ := Cubic32.scaled Boundary31.eta
    let M : ℝ := 7 * ((rb7B : ℝ) / ((scale - lb7B : ℤ) : ℝ)) *
      ((b7maxB : ℝ) / (scale : ℝ))
    have hδ : 0 < δ := div_pos (by norm_num [Boundary31.eta]) I.scale_pos
    have h0_dom : (0 : V 33) ∈ Cubic32.domain Boundary31.box := by
      intro j; simp [Cubic32.scaled]; exact div_nonneg (by norm_num [Boundary31.box]) I.scale_pos.le
    have hM0 := (low_taylor7_basis_on_box .product20 Boundary31.box r7numB
      lb7B rb7B b7maxB
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      bounds7B_ok.1 bounds7B_ok.2.1 bounds7B_ok.2.2 h0_dom).1
    refine ⟨δ, M, hδ, hM0, fun q hdeg hnear => ?_⟩
    have hnear' : ∀ i : Fin 33, |Cubic32.scaled (Boundary31.target i) - q.coeff i.val| ≤
        Cubic32.scaled Boundary31.eta := by
      intro i
      rw [← Boundary31.target_coeff i]
      exact hnear i
    obtain ⟨w, hw, hwire⟩ := exists_wire_param_in_box .product20 Boundary31.box Boundary31.target
      Boundary31.eta Boundary31.eb Boundary31.rb Boundary31.lb Boundary31.r Boundary31.fc Boundary31.ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      center_B_eq jac_B_eq
      bounds33_B_ok.1 bounds33_B_ok.2.1 bounds33_B_ok.2.2 q hdeg hnear'
    obtain ⟨_, U, hU⟩ := low_taylor7_basis_on_box .product20 Boundary31.box r7numB
      lb7B rb7B b7maxB
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      bounds7B_ok.1 bounds7B_ok.2.1 bounds7B_ok.2.2 hw
    exact ⟨Cubic32.par Boundary31.box w, hwire, U, hU⟩
  | product24 =>
    let δ : ℝ := Cubic32.scaled TaylorC.eta
    let M : ℝ := 7 * ((TaylorC.rb7 : ℝ) / ((scale - TaylorC.lb7 : ℤ) : ℝ)) *
      ((TaylorC.b7max : ℝ) / (scale : ℝ))
    have hδ : 0 < δ := div_pos (by norm_num [TaylorC.eta]) I.scale_pos
    have h0_dom : (0 : V 33) ∈ Cubic32.domain TaylorC.box := by
      intro j; simp [Cubic32.scaled]; exact div_nonneg (by norm_num [TaylorC.box]) I.scale_pos.le
    have hM0 := (low_taylor7_basis_on_box .product24 TaylorC.box TaylorC.r7num
      TaylorC.lb7 TaylorC.rb7 TaylorC.b7max
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      TaylorC.bounds7_ok.1 TaylorC.bounds7_ok.2.1 TaylorC.bounds7_ok.2.2 h0_dom).1
    refine ⟨δ, M, hδ, hM0, fun q hdeg hnear => ?_⟩
    have hnear' : ∀ i : Fin 33, |Cubic32.scaled (TaylorC.target i) - q.coeff i.val| ≤
        Cubic32.scaled TaylorC.eta := by
      intro i
      have ht : Cubic32.scaled (TaylorC.target i) = (X ^ 32 + X ^ 31 : ℝ[X]).coeff i.val :=
        (Boundary31.target_coeff i).symm
      rw [ht]
      exact hnear i
    obtain ⟨w, hw, hwire⟩ := exists_wire_param_in_box .product24 TaylorC.box TaylorC.target
      TaylorC.eta TaylorC.eb TaylorC.rb TaylorC.lb TaylorC.rnum TaylorC.fc TaylorC.ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (center_eq_of_list .product24 TaylorC.box TaylorC.fc TaylorC.center_list_eq)
      (fastJet_slope_eq .product24 TaylorC.box TaylorC.ji TaylorC.fastJet_slopes_eq)
      TaylorC.bounds33_ok.1 TaylorC.bounds33_ok.2.1 TaylorC.bounds33_ok.2.2 q hdeg hnear'
    obtain ⟨_, U, hU⟩ := low_taylor7_basis_on_box .product24 TaylorC.box TaylorC.r7num
      TaylorC.lb7 TaylorC.rb7 TaylorC.b7max
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      TaylorC.bounds7_ok.1 TaylorC.bounds7_ok.2.1 TaylorC.bounds7_ok.2.2 hw
    exact ⟨Cubic32.par TaylorC.box w, hwire, U, hU⟩

end MultiplicationBudget.DropUnion
