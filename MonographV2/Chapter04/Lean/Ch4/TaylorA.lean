import Ch4.PrefixTaylor
import DropUnion.TaylorDropCerts

/-! Simultaneous initial Taylor minors for the A history. -/
namespace MultiplicationBudget.DropUnion.LowFlags.CertA
open MatrixCertificates.Dyadic Cubic32
open Degree30 (padd pscale pmul)
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private def pVal (r : Fin 35) : I := (inputJet TaylorA.box r).val
private def a_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 1208925819614629174706176 1208925819614629174706176]
private def b_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 4722366465277459169280 4722366500461831258112,I.mk 151115727170353670127616 151115727733303623548928,I.mk 1208925819614629174706176 1208925819614629174706176]
private def c_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 43354291514183025950827 43354291740079123043816,I.mk 267810712890903506323516 267810713693868062372421,I.mk (-60636147246351456589824) (-60636146281583546198428),I.mk 602038529745908282975473 602038531584291724083238,I.mk 954332313350081946789540 954332314687088086165156,I.mk 302231454340707340255232 302231455466607247097856,I.mk 1208925819614629174706176 1208925819614629174706176]
private def d_I : List I := [I.mk 0 0,I.mk 0 0,I.mk 172699849785957718089855 172699850345062646877654,I.mk 298435882743911928454454 298435886873692006263859,I.mk (-5144161866387825512034020) (-5144161861001731859212201),I.mk 1868732618727376815492267 1868732627541705836378459,I.mk 3043367744933073987887709 3043367750618145585586179,I.mk 1019585323748162069936474 1019585331386071594459823,I.mk 3656197987635879609175660 3656197991602808770661541,I.mk 679171773258958397286226 679171777364249344895952,I.mk (-20322702514250084584424) (-20322700297634642988008),I.mk 453347181511061010382848 453347183199910870646784,I.mk 1208925819614629174706176 1208925819614629174706176]
private def e_I : List I := [I.mk 0 0,I.mk 0 0,I.mk (-31226471245685201699376) (-31226470965404231286886),I.mk 5414589522432595242007 5414590515203466185396,I.mk (-50086479941797895094215) (-50086475537562307708091),I.mk 28763806602896491045707 28763812501283781943787,I.mk (-78656464829910766637667) (-78656454025147817051864),I.mk 10667003761840887321322 10667020534062073211432,I.mk (-56933345926537171265098) (-56933329252302770825646),I.mk 69380950859225028758667 69380970504689266319817,I.mk (-26285613350484194936821) (-26285599002507044095646),I.mk 66365610496548625977398 66365624130750954568070,I.mk 41600470327968538208345 41600476993637350977743,I.mk 75557861005433181784726 75557866446395464217962,I.mk (-151115729070309762531328) (-151115725833347530358784),I.mk 604462908681414680510464 604462910933214494195712,I.mk 1208925819614629174706176 1208925819614629174706176]
private theorem gi_a : pmul ([0, 1] : List I) [0, 1] = a_I := by decide +kernel
private theorem gi_b : pmul (padd a_I (pscale (pVal 0) [0, 1])) (padd a_I (pscale (pVal 1) [0, 1])) = b_I := by decide +kernel
private theorem gi_c : pmul (padd (padd b_I (pscale (pVal 2) [0, 1])) (pscale (pVal 3) a_I)) (padd (padd b_I (pscale (pVal 4) [0, 1])) (pscale (pVal 5) a_I)) = c_I := by decide +kernel
private theorem gi_d : pmul (padd (padd b_I (pscale (pVal 6) [0, 1])) (pscale (pVal 7) a_I)) (padd (padd (padd c_I (pscale (pVal 8) [0, 1])) (pscale (pVal 9) a_I)) (pscale (pVal 10) b_I)) = d_I := by decide +kernel
private theorem gi_e : pmul (padd (padd b_I (pscale (pVal 11) [0, 1])) (pscale (pVal 12) a_I)) (padd (padd (padd (padd d_I (pscale (pVal 13) [0, 1])) (pscale (pVal 14) a_I)) (pscale (pVal 15) b_I)) (pscale (pVal 16) c_I)) = e_I := by decide +kernel
private def b7List (j : Fin 7) : List I := ([[1], [0, 1], a_I, b_I, c_I, d_I, e_I])[j.val]?.getD []
private lemma b7Entry_eq (j : Fin 7) (k : ℕ) : basis7EntryShape .square16 pVal j k = (b7List j)[k]?.getD 0 := by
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
private lemma J7Box_eq : J7Box .square16 TaylorA.box = J7Fast := by
  funext i j; exact b7Entry_eq j i.val

private def r2 : Fin 2 → Fin 2 → ℤ := readInts [
    [1208925819614629174706176,0],
    [0,1208925819614629174706176]]

private theorem prefix2 : certified .square16 TaylorA.box 2 (by decide) := by
  refine ⟨r2,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r3 : Fin 3 → Fin 3 → ℤ := readInts [
    [1208925819614629174706176,0,0],
    [0,1208925819614629174706176,0],
    [0,0,1208925819614629174706176]]

private theorem prefix3 : certified .square16 TaylorA.box 3 (by decide) := by
  refine ⟨r3,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r4 : Fin 4 → Fin 4 → ℤ := readInts [
    [1208925819614629174706176,0,0,0],
    [0,1208925819614629174706176,0,0],
    [0,0,1208925819614629174706176,(-37778931862957161709568)],
    [0,0,0,9671406556917033397649408]]

private theorem prefix4 : certified .square16 TaylorA.box 4 (by decide) := by
  refine ⟨r4,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r5 : Fin 5 → Fin 5 → ℤ := readInts [
    [1208925819614629174706176,0,0,0,0],
    [0,1208925819614629174706176,0,0,0],
    [0,0,1208925819614629174706176,(-191359251680227702709760),19197539977158817625024],
    [0,0,0,266184472081394008229429,1175652760604454923677497],
    [0,0,0,5307020618119353215220658,(-663377577264919151902582)]]

private theorem prefix5 : certified .square16 TaylorA.box 5 (by decide) := by
  refine ⟨r5,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private def r6 : Fin 6 → Fin 6 → ℤ := readInts [
    [1208925819614629174706176,0,0,0,0,0],
    [0,1208925819614629174706176,0,0,0,0],
    [0,0,1208925819614629174706176,(-802116816773086362746418),95542235613766150129606,279378575885660139376472],
    [0,0,0,69150465241206028578590802,(-7434882335536124397617674),(-31509707553536495104937251)],
    [0,0,0,(-52358959509121627023023796),6544869938640203377877974,26378125013563976721758671],
    [0,0,0,16868176142369182203843878,(-2108522017796147775480485),(-7716002711693096766891119)]]

private theorem prefix6 : certified .square16 TaylorA.box 6 (by decide) := by
  refine ⟨r6,?_⟩
  rw [J7Box_eq]
  unfold regular
  decide +kernel

private theorem prefix7 : certified .square16 TaylorA.box 7 (by decide) := by
  refine ⟨TaylorA.r7num,?_,?_⟩
  · intro i
    exact le_trans (TaylorA.bounds7_ok.1 i) (by decide +kernel)
  intro i
  exact le_trans (TaylorA.bounds7_ok.2.1 i) (by decide +kernel)

theorem certificate (i : Fin 6) : certified .square16 TaylorA.box (i.val+2) (by omega) := by
  fin_cases i
  · exact prefix2
  · exact prefix3
  · exact prefix4
  · exact prefix5
  · exact prefix6
  · exact prefix7

theorem all_prefixes {w : V 33} (hw : w ∈ domain TaylorA.box) (i : Fin 6) :
    Function.Bijective (evaluateLow .square16 (par TaylorA.box w) (n:=i.val+2) (by omega)) ∧
    ∃ U, boundedBasis .square16 (par TaylorA.box w) (n:=i.val+2) (by omega) U := by
  apply all_rows (certificate i) _ hw
  intro j k
  exact le_trans (TaylorA.bounds7_ok.2.2 j k) (by decide +kernel)

#print axioms certificate
#print axioms all_prefixes
end MultiplicationBudget.DropUnion.LowFlags.CertA
