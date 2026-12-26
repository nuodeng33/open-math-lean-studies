import Ch4.PrefixTaylor
import DropUnion.TaylorDropCerts

/-! Simultaneous initial Taylor minors for the B history. -/
namespace MultiplicationBudget.DropUnion.LowFlags.CertB
open MatrixCertificates.Dyadic Cubic32
open Degree30 (padd pscale pmul)
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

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

private def r2 : Fin 2 → Fin 2 → ℤ := readInts [
    [1208925819614629174706176,0],
    [0,1208925819614629174706176]]

private theorem prefix2 : certified .product20 Boundary31.box 2 (by decide) := by
  refine ⟨r2,?_⟩
  rw [J7BoxB_eq]
  unfold regular
  decide +kernel

private def r3 : Fin 3 → Fin 3 → ℤ := readInts [
    [1208925819614629174706176,0,0],
    [0,1208925819614629174706176,0],
    [0,0,1208925819614629174706176]]

private theorem prefix3 : certified .product20 Boundary31.box 3 (by decide) := by
  refine ⟨r3,?_⟩
  rw [J7BoxB_eq]
  unfold regular
  decide +kernel

private def r4 : Fin 4 → Fin 4 → ℤ := readInts [
    [1208925819614629174706176,0,0,0],
    [0,1208925819614629174706176,0,0],
    [0,0,1208925819614629174706176,(-37778931862957161709568)],
    [0,0,0,9671406556917033397649408]]

private theorem prefix4 : certified .product20 Boundary31.box 4 (by decide) := by
  refine ⟨r4,?_⟩
  rw [J7BoxB_eq]
  unfold regular
  decide +kernel

private def r5 : Fin 5 → Fin 5 → ℤ := readInts [
    [1208925819614629174706176,0,0,0,0],
    [0,1208925819614629174706176,0,0,0],
    [0,0,1208925819614629174706176,(-26558896973395699678627),(-1402504361195182753868)],
    [0,0,0,6992498322827171130710011,334863529261232783367425],
    [0,0,0,28324093934183998176649723,(-3540511741772999772081215)]]

private theorem prefix5 : certified .product20 Boundary31.box 5 (by decide) := by
  refine ⟨r5,?_⟩
  rw [J7BoxB_eq]
  unfold regular
  decide +kernel

private def r6 : Fin 6 → Fin 6 → ℤ := readInts [
    [1208925819614629174706176,0,0,0,0,0],
    [0,1208925819614629174706176,0,0,0,0],
    [0,0,1208925819614629174706176,236494704596281526684737,(-34284204557404836049288),(-641454089571167324311245)],
    [0,0,0,2836241732439812489039086,854395603059652613576290,10134998233449043594970517],
    [0,0,0,8917065862852593210123418,(-1114633232856574151265427),47323881705077422664639095],
    [0,0,0,(-9041076606724841004292319),1130134575840605125536540,22046592515380240012411288]]

private theorem prefix6 : certified .product20 Boundary31.box 6 (by decide) := by
  refine ⟨r6,?_⟩
  rw [J7BoxB_eq]
  unfold regular
  decide +kernel

private theorem prefix7 : certified .product20 Boundary31.box 7 (by decide) := by
  refine ⟨r7numB,?_,?_⟩
  · intro i
    exact le_trans (bounds7B_ok.1 i) (by decide +kernel)
  intro i
  exact le_trans (bounds7B_ok.2.1 i) (by decide +kernel)

theorem certificate (i : Fin 6) : certified .product20 Boundary31.box (i.val+2) (by omega) := by
  fin_cases i
  · exact prefix2
  · exact prefix3
  · exact prefix4
  · exact prefix5
  · exact prefix6
  · exact prefix7

theorem all_prefixes {w : V 33} (hw : w ∈ domain Boundary31.box) (i : Fin 6) :
    Function.Bijective (evaluateLow .product20 (par Boundary31.box w) (n:=i.val+2) (by omega)) ∧
    ∃ U, boundedBasis .product20 (par Boundary31.box w) (n:=i.val+2) (by omega) U := by
  apply all_rows (certificate i) _ hw
  intro j k
  exact le_trans (bounds7B_ok.2.2 j k) (by decide +kernel)

#print axioms certificate
#print axioms all_prefixes
end MultiplicationBudget.DropUnion.LowFlags.CertB
