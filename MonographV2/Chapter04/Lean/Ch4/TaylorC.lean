import Ch4.PrefixTaylor
import DropUnion.TaylorDropCerts

/-! Simultaneous initial Taylor minors for the C history. -/
namespace MultiplicationBudget.DropUnion.LowFlags.CertC
open MatrixCertificates.Dyadic Cubic32
open Degree30 (padd pscale pmul)
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private def pVal (r : Fin 35) : I := (inputJet TaylorC.box r).val
private def a_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 1208925819614629174706176 1208925819614629174706176]
private def b_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 4722365356969738371072 4722367608769552056320,I.mk 151115709437430137356288 151115745466227156320256,I.mk 1208925819614629174706176 1208925819614629174706176]
private def c_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 82591788772001734971351 82591808883719344248799,I.mk (-195079869815389024303025) (-195079826000509642341361),I.mk (-202243128200913332561332) (-202243074718658524504954),I.mk 640467906146115179487827 640468019299055817094300,I.mk (-256064944447258497746228) (-256064894907662596670772),I.mk 302231418874860274712576 302231490932454312640512,I.mk 1208925819614629174706176 1208925819614629174706176]
private def d_I : List I := [I.mk 0 0,I.mk 0 0,I.mk (-640351182131979573847109) (-640351129650763628844635),I.mk 11900028945626574396532 11900107260736695883620,I.mk 182524902554576936872767 182525002414315783558977,I.mk 377726576885695213735279 377726722123372185462781,I.mk (-219810156544599614556233) (-219809952621272634185696),I.mk 282557762588758606316563 282557950980210529001366,I.mk 615217683625773923429206 615217880031305633742695,I.mk (-201518543576988362466860) (-201518362181083692004520),I.mk (-70306985359089507450215) (-70306879524498264243559),I.mk 453347128312290412068864 453347236398681468960768,I.mk 1208925819614629174706176 1208925819614629174706176]
private def e_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 10099976018793575813469 10099982759744302297205,I.mk (-3096457599719798153082) (-3096435047801592883379),I.mk 16000925079102810150892 16000962419563016719365,I.mk (-17334436027257549683830) (-17334369689804659170312),I.mk (-14263949018919565417989) (-14263836330535061877763),I.mk (-23927561614281842905646) (-23927408193681700077016),I.mk 15059772247625143767925 15059965431481176297263,I.mk (-2189115789260238059326) (-2188858312196762024921),I.mk (-16394675089278678751045) (-16394357742922825176162),I.mk 38665068480443158221528 38665426116417945871207,I.mk 135017380815089688943188 135017797968300707443305,I.mk 137712604682045461740562 137713144565771582278306,I.mk 63775578070981653103844 63776257971866901474749,I.mk 66118169683706451985332 66118894975067087400812,I.mk (-257105705529982349873037) (-257104886810282927117170),I.mk (-32834833749008242919144) (-32833962625500194534347),I.mk (-13272233942991489589837) (-13271412370355680857571),I.mk 154785716342501081598446 154786482047987493952148,I.mk (-348906280069515915197659) (-348905630809677088190773),I.mk (-455767332459228186857062) (-455766877719616213205852),I.mk 29391182132733982377266 29391474866709761459506,I.mk 906694256624580824137728 906694472797362937921536,I.mk 1208925819614629174706176 1208925819614629174706176]
private theorem gi_a : pmul ([0, 1] : List I) [0, 1] = a_I := by decide +kernel
private theorem gi_b : pmul (padd a_I (pscale (pVal 0) [0, 1])) (padd a_I (pscale (pVal 1) [0, 1])) = b_I := by decide +kernel
private theorem gi_c : pmul (padd (padd b_I (pscale (pVal 2) [0, 1])) (pscale (pVal 3) a_I)) (padd (padd b_I (pscale (pVal 4) [0, 1])) (pscale (pVal 5) a_I)) = c_I := by decide +kernel
private theorem gi_d : pmul (padd (padd b_I (pscale (pVal 6) [0, 1])) (pscale (pVal 7) a_I)) (padd (padd (padd c_I (pscale (pVal 8) [0, 1])) (pscale (pVal 9) a_I)) (pscale (pVal 10) b_I)) = d_I := by decide +kernel
private theorem gi_e : pmul (padd (padd (padd (padd d_I (pscale (pVal 11) [0, 1])) (pscale (pVal 12) a_I)) (pscale (pVal 13) b_I)) (pscale (pVal 14) c_I)) (padd (padd (padd (padd d_I (pscale (pVal 15) [0, 1])) (pscale (pVal 16) a_I)) (pscale (pVal 17) b_I)) (pscale (pVal 18) c_I)) = e_I := by decide +kernel
private def b7List (j : Fin 7) : List I := ([[1], [0, 1], a_I, b_I, c_I, d_I, e_I])[j.val]?.getD []
private lemma b7Entry_eq (j : Fin 7) (k : ℕ) : basis7EntryShape .product24 pVal j k = (b7List j)[k]?.getD 0 := by
  unfold basis7EntryShape basis8ListShape; dsimp only []
  fin_cases j
  · rfl
  · rfl
  · dsimp [b7List]; rw [gi_a]; rfl
  · dsimp [b7List]; rw [gi_a, gi_b]; rfl
  · dsimp [b7List]; rw [gi_a, gi_b, gi_c]; rfl
  · dsimp [b7List]; rw [gi_a, gi_b, gi_c, gi_d]; rfl
  · dsimp [b7List]; rw [gi_a, gi_b, gi_c, gi_d, gi_e]; rfl
private def J7Fast : RI 7 := fun i j => (b7List j)[i.val]?.getD 0
private lemma J7Box_eq : J7Box .product24 TaylorC.box = J7Fast := by
  funext i j; exact b7Entry_eq j i.val

private def r2 : Fin 2 → Fin 2 → ℤ := readInts [
    [1208925819614629174706176,0],
    [0,1208925819614629174706176]]

private theorem prefix2 : certified .product24 TaylorC.box 2 (by decide) := by
  refine ⟨r2,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r3 : Fin 3 → Fin 3 → ℤ := readInts [
    [1208925819614629174706176,0,0],
    [0,1208925819614629174706176,0],
    [0,0,1208925819614629174706176]]

private theorem prefix3 : certified .product24 TaylorC.box 3 (by decide) := by
  refine ⟨r3,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r4 : Fin 4 → Fin 4 → ℤ := readInts [
    [1208925819614629174706176,0,0,0],
    [0,1208925819614629174706176,0,0],
    [0,0,1208925819614629174706176,(-37778931862957161709568)],
    [0,0,0,9671406556917033397649408]]

private theorem prefix4 : certified .product24 TaylorC.box 4 (by decide) := by
  refine ⟨r4,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r5 : Fin 5 → Fin 5 → ℤ := readInts [
    [1208925819614629174706176,0,0,0,0],
    [0,1208925819614629174706176,0,0,0],
    [0,0,1208925819614629174706176,593655739548806538038475,(-78929333926470462468505)],
    [0,0,0,(-1439915691539948044893520),1388915281057122680317866],
    [0,0,0,(-8607221927503068341995958),1075902740937883542749495]]

private theorem prefix5 : certified .product24 TaylorC.box 5 (by decide) := by
  refine ⟨r5,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r6 : Fin 6 → Fin 6 → ℤ := readInts [
    [1208925819614629174706176,0,0,0,0,0],
    [0,1208925819614629174706176,0,0,0,0],
    [0,0,1208925819614629174706176,9352029040323260909355762,(-1173725996523277258883166),2322000701803847116201498],
    [0,0,0,(-4089090283564804929590883),1720062105060229790905036,(-702343351971387788723910)],
    [0,0,0,(-9660188926670768397323034),1207523615833846049665379,(-279160299187920377492837)],
    [0,0,0,16379679669135567207109387,(-2047459958641945900888673),4342544714746503285981580]]

private theorem prefix6 : certified .product24 TaylorC.box 6 (by decide) := by
  refine ⟨r6,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private theorem prefix7 : certified .product24 TaylorC.box 7 (by decide) := by
  refine ⟨TaylorC.r7num,?_,?_⟩
  · intro i
    exact le_trans (TaylorC.bounds7_ok.1 i) (by decide +kernel)
  intro i
  exact le_trans (TaylorC.bounds7_ok.2.1 i) (by decide +kernel)

theorem certificate (i : Fin 6) : certified .product24 TaylorC.box (i.val+2) (by omega) := by
  fin_cases i
  · exact prefix2
  · exact prefix3
  · exact prefix4
  · exact prefix5
  · exact prefix6
  · exact prefix7

theorem all_prefixes {w : V 33} (hw : w ∈ domain TaylorC.box) (i : Fin 6) :
    Function.Bijective (evaluateLow .product24 (par TaylorC.box w) (n:=i.val+2) (by omega)) ∧
    ∃ U, boundedBasis .product24 (par TaylorC.box w) (n:=i.val+2) (by omega) U := by
  apply all_rows (certificate i) _ hw
  intro j k
  exact le_trans (TaylorC.bounds7_ok.2.2 j k) (by decide +kernel)

#print axioms certificate
#print axioms all_prefixes
end MultiplicationBudget.DropUnion.LowFlags.CertC
