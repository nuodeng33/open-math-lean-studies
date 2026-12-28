import Chapter10Matrix101Core

namespace MF25.Tables101.F5
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 39 39 := rows
  [6801354700832721764261188868155999171739486184035303202454779725037266298076135424,
   7184673214506715342347997165184982060399827540935624025033742753093660484803362870,
   1188288348080195952712869458119495043132495286591417349731140298425084175392096334,
   9810031288814209685514965308616133758198778796129631820192251635663010161818207950,
   10689925678736814473510317123075149952136747006485120758038136722314978156009750528,
   2533530949234202989525588613090166800748450717057605903282254201365294466426186788,
   4345450235462698488781367165854295504268975984743355702168205354286933786429248993,
   3368763230285828169477050400575372862733832172702110386644427536184714539650342234,
   2037940771021193862774494416321811009865917054234765018867182487700664310799794176,
   6101779996576161249990156181495525357718667283540824669819173528602745767281968942,
   5718284454484492961211606835530299425668178823263174840307510171162958445483829399,
   4322374481655877913614292705303711492616195461338812039090622157962819297506504879,
   9161470144631105937004274089102375321458993131553359356752990624312604761117425664,
   3115276034720962877068392045145008601317014251568491942726224112920995018444729532,
   3597690701789685761214679531802983880298230126035922009755621459503920150304802087,
   2271574887590837449305956659444105551002672659798369461550351751859284285025572278,
   6765963359101685974470891523217168101160755463670523631118675548827659434561896448,
   713279326334743690598376414372660916873279657416372173315861873522847575492549336,
   751266312092342129379359595577155822400677530944913008862307881486263435630641292,
   11199410871034665287932129878633720535275989233155481557323422703468654960980221585,
   1621089249328573814394687703867622577754595281020803014507036143326921369552158720,
   8117488623893289733036957459496755729898315544943840311769223425041680955536005271,
   3394097719725095095869978481687891576191314592985551238675219839614912336420050248,
   10161913751466875983217398752705459867403341891456165030166358639154090472226592829,
   4864194084681226759758370979065476547230240036622738590183352772785546167616274432,
   7114265962740720526806229999306232397124308678041839441754502964466561238717515477,
   9989615122681757065889629709724253899399995954028101329893822755690890386264300833,
   789238880241547325414677358353434353346044144362364446452287575124884492403495625,
   5247697484235170187220820908411764154906561834436667669880361006920780251721105408,
   5514482457837946490858774505980167841966812343246437458429873644828350283202237098,
   5337552145483327452861084900003000434139327162794912186885166779845444999751065622,
   7058685759906795273020887246129614862735338265269372070648670311006089233336706314,
   542833314344538324145701182347816330682004117757488480690955375077655849222537216,
   914294336617848679064516497628599720409419798919898210769795524191278780477659746,
   9183702181590022091434261963009055347658549023806476711985311184111807300389318026,
   17608728391816,
   3820212608117535919414453937406631455895083334088813488809278547636115272315699200,
   385,
   807403520]

def moves : Fin 39 → Fin 39 := ![1, 3, 2, 5, 6, 7, 7, 9, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 37, 38]
def L : List ℕ :=
  [1,
   209,
   16464,
   2457647,
   376219847,
   53287635364,
   4451496083495,
   775745296690570,
   72057594037927936,
   12899080654077895594,
   1210010028743901824789,
   179777429436572378434532,
   22062896207966982438387712,
   3740036816189761310952678062,
   481425117484370881836335935272,
   66929077002189500512233503615105,
   5736844594892857779635427840360448,
   956567253045184215313626062709105974,
   138722625840935161138271789296560989018,
   12058243141949585638746423537868753800781,
   1478082322542251440564829365070299381366784,
   230467804699004368437575523415230856339484821,
   37770582115819231484356979899323625501851633059,
   4056298693160462596232475282203662877789193260419,
   637904969405991091993116051586595812852393163358208,
   55091223854486452585414667881085642020874470759727314,
   10016060180705111554642427187100643394715240600518953568,
   1193464665018545074232152048516943069160104555088311787741,
   116160104291196002363449586361964571713963966853283420569600,
   16642283818504678685643885727107431770201633750471405032202380,
   2011400332034539905351318492351937247421803097688487725101093440,
   318398006739334165254459248373672198732009121756969125470754475723,
   45762343886838191037732904291279355514734227004586889864661511962624,
   5182548037525199635121505390228024244308603227622874502806989840679452,
   599573990803091972677025869914346833894234425338738269064759906036155339,
   89858042077581286619249163092159561460127342043982686301101707443129667473,
   11789020396676399437667200370574370972241223016016019367099907739880681111552,
   926412434190356427750731693103489078319216070186959809388837878123694583710778,
   118582881699927996783990902026432219211785845002671578009090592455103635768999936]
def U : List ℕ :=
  [54,
   1664,
   1196248,
   143496704,
   26367495808,
   1331764270464,
   237749276110518,
   33038441478855896,
   177151517400339271,
   461247646874566387512,
   16270070747302840538288,
   10811592533746486023510859,
   861991865869513355336027820,
   162347955560642513269337364659,
   30989925897320816328883770171802,
   165316197516175309005316422910936,
   412316123812553267697480278013842860,
   26855959087924594623792990811643666099,
   7859382451849492723463184772500751249731,
   366604730293687807005719948168708854779947,
   95165690367543691037273689738737017639332950,
   17436713067899683583970844768316123706464866996,
   1607536003319552533085712218262360829610781382148,
   53336453326537732873160279310141006445295183518806,
   25080788103812246042503813677326003858775067243104098,
   2514486148475453660918751667288077891946469489751657000,
   264506093533068536423137413275521710795211929130242052749,
   43261875170525730720723994634384346191148524793971528511402,
   1923498423656457170340810272284420734615351496688082464157642,
   1093535906718336629069832664249392127058084683705092664302640040,
   88208144041511162410976387915372870712940767986369894993376470413,
   5604938994221999228982183610627851623379709365519117418265290360109,
   1097025463932260642176258304977528084428738769822563590202326505987765,
   88491192321920824246638591115238176652005018200144519473914297915334810,
   21792437699306702769886002802568672668334368442437838347478690415758552745,
   1583094970182115614374986106464582674421607608919174106832152196709270788905,
   202636156165337519154774377656415963974606766278941723897838453139895512338458,
   31252764842758917511542581887594700752693943606060749614447938655062813057870485,
   1473095612927363082678177202857820481737353114854942792258695306149849144549367056]
private theorem decomposition_0 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 0 j = (tune moves A) 0 j := by decide +kernel
private theorem decomposition_1 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 1 j = (tune moves A) 1 j := by decide +kernel
private theorem decomposition_2 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 2 j = (tune moves A) 2 j := by decide +kernel
private theorem decomposition_3 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 3 j = (tune moves A) 3 j := by decide +kernel
private theorem decomposition_4 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 4 j = (tune moves A) 4 j := by decide +kernel
private theorem decomposition_5 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 5 j = (tune moves A) 5 j := by decide +kernel
private theorem decomposition_6 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 6 j = (tune moves A) 6 j := by decide +kernel
private theorem decomposition_7 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 7 j = (tune moves A) 7 j := by decide +kernel
private theorem decomposition_8 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 8 j = (tune moves A) 8 j := by decide +kernel
private theorem decomposition_9 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 9 j = (tune moves A) 9 j := by decide +kernel
private theorem decomposition_10 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 10 j = (tune moves A) 10 j := by decide +kernel
private theorem decomposition_11 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 11 j = (tune moves A) 11 j := by decide +kernel
private theorem decomposition_12 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 12 j = (tune moves A) 12 j := by decide +kernel
private theorem decomposition_13 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 13 j = (tune moves A) 13 j := by decide +kernel
private theorem decomposition_14 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 14 j = (tune moves A) 14 j := by decide +kernel
private theorem decomposition_15 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 15 j = (tune moves A) 15 j := by decide +kernel
private theorem decomposition_16 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 16 j = (tune moves A) 16 j := by decide +kernel
private theorem decomposition_17 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 17 j = (tune moves A) 17 j := by decide +kernel
private theorem decomposition_18 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 18 j = (tune moves A) 18 j := by decide +kernel
private theorem decomposition_19 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 19 j = (tune moves A) 19 j := by decide +kernel
private theorem decomposition_20 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 20 j = (tune moves A) 20 j := by decide +kernel
private theorem decomposition_21 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 21 j = (tune moves A) 21 j := by decide +kernel
private theorem decomposition_22 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 22 j = (tune moves A) 22 j := by decide +kernel
private theorem decomposition_23 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 23 j = (tune moves A) 23 j := by decide +kernel
private theorem decomposition_24 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 24 j = (tune moves A) 24 j := by decide +kernel
private theorem decomposition_25 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 25 j = (tune moves A) 25 j := by decide +kernel
private theorem decomposition_26 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 26 j = (tune moves A) 26 j := by decide +kernel
private theorem decomposition_27 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 27 j = (tune moves A) 27 j := by decide +kernel
private theorem decomposition_28 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 28 j = (tune moves A) 28 j := by decide +kernel
private theorem decomposition_29 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 29 j = (tune moves A) 29 j := by decide +kernel
private theorem decomposition_30 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 30 j = (tune moves A) 30 j := by decide +kernel
private theorem decomposition_31 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 31 j = (tune moves A) 31 j := by decide +kernel
private theorem decomposition_32 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 32 j = (tune moves A) 32 j := by decide +kernel
private theorem decomposition_33 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 33 j = (tune moves A) 33 j := by decide +kernel
private theorem decomposition_34 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 34 j = (tune moves A) 34 j := by decide +kernel
private theorem decomposition_35 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 35 j = (tune moves A) 35 j := by decide +kernel
private theorem decomposition_36 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 36 j = (tune moves A) 36 j := by decide +kernel
private theorem decomposition_37 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 37 j = (tune moves A) 37 j := by decide +kernel
private theorem decomposition_38 : ∀ j : Fin 39, (low (n:=39) L * high (n:=39) U) 38 j = (tune moves A) 38 j := by decide +kernel

theorem decomposition : low (n:=39) L * high (n:=39) U = tune moves A := by
  ext i j
  fin_cases i
  · exact decomposition_0 j
  · exact decomposition_1 j
  · exact decomposition_2 j
  · exact decomposition_3 j
  · exact decomposition_4 j
  · exact decomposition_5 j
  · exact decomposition_6 j
  · exact decomposition_7 j
  · exact decomposition_8 j
  · exact decomposition_9 j
  · exact decomposition_10 j
  · exact decomposition_11 j
  · exact decomposition_12 j
  · exact decomposition_13 j
  · exact decomposition_14 j
  · exact decomposition_15 j
  · exact decomposition_16 j
  · exact decomposition_17 j
  · exact decomposition_18 j
  · exact decomposition_19 j
  · exact decomposition_20 j
  · exact decomposition_21 j
  · exact decomposition_22 j
  · exact decomposition_23 j
  · exact decomposition_24 j
  · exact decomposition_25 j
  · exact decomposition_26 j
  · exact decomposition_27 j
  · exact decomposition_28 j
  · exact decomposition_29 j
  · exact decomposition_30 j
  · exact decomposition_31 j
  · exact decomposition_32 j
  · exact decomposition_33 j
  · exact decomposition_34 j
  · exact decomposition_35 j
  · exact decomposition_36 j
  · exact decomposition_37 j
  · exact decomposition_38 j

theorem determinant : A.det = 37 :=
  det_value A moves L U _ decomposition (by decide +kernel)

def X : Mat 39 5 := cols
  [11043435598412998180937949415142224800030824431961679487279719017822625243917864715,
   8346074736144605742110993140649542941758024328467825726318910210061549377352604706,
   21807821282964796393461311087228836060921504075757010541090066862912078552272651,
   3245129508929256515939122675913992567832911228010851701955470025097252224334447568,
   1923657329129248012158149096828073143660304591708405733878219374790692962210351282]

private theorem solved_0 : ∀ j : Fin 5, (A * X) 0 j = (basis long) 0 j := by decide +kernel
private theorem solved_1 : ∀ j : Fin 5, (A * X) 1 j = (basis long) 1 j := by decide +kernel
private theorem solved_2 : ∀ j : Fin 5, (A * X) 2 j = (basis long) 2 j := by decide +kernel
private theorem solved_3 : ∀ j : Fin 5, (A * X) 3 j = (basis long) 3 j := by decide +kernel
private theorem solved_4 : ∀ j : Fin 5, (A * X) 4 j = (basis long) 4 j := by decide +kernel
private theorem solved_5 : ∀ j : Fin 5, (A * X) 5 j = (basis long) 5 j := by decide +kernel
private theorem solved_6 : ∀ j : Fin 5, (A * X) 6 j = (basis long) 6 j := by decide +kernel
private theorem solved_7 : ∀ j : Fin 5, (A * X) 7 j = (basis long) 7 j := by decide +kernel
private theorem solved_8 : ∀ j : Fin 5, (A * X) 8 j = (basis long) 8 j := by decide +kernel
private theorem solved_9 : ∀ j : Fin 5, (A * X) 9 j = (basis long) 9 j := by decide +kernel
private theorem solved_10 : ∀ j : Fin 5, (A * X) 10 j = (basis long) 10 j := by decide +kernel
private theorem solved_11 : ∀ j : Fin 5, (A * X) 11 j = (basis long) 11 j := by decide +kernel
private theorem solved_12 : ∀ j : Fin 5, (A * X) 12 j = (basis long) 12 j := by decide +kernel
private theorem solved_13 : ∀ j : Fin 5, (A * X) 13 j = (basis long) 13 j := by decide +kernel
private theorem solved_14 : ∀ j : Fin 5, (A * X) 14 j = (basis long) 14 j := by decide +kernel
private theorem solved_15 : ∀ j : Fin 5, (A * X) 15 j = (basis long) 15 j := by decide +kernel
private theorem solved_16 : ∀ j : Fin 5, (A * X) 16 j = (basis long) 16 j := by decide +kernel
private theorem solved_17 : ∀ j : Fin 5, (A * X) 17 j = (basis long) 17 j := by decide +kernel
private theorem solved_18 : ∀ j : Fin 5, (A * X) 18 j = (basis long) 18 j := by decide +kernel
private theorem solved_19 : ∀ j : Fin 5, (A * X) 19 j = (basis long) 19 j := by decide +kernel
private theorem solved_20 : ∀ j : Fin 5, (A * X) 20 j = (basis long) 20 j := by decide +kernel
private theorem solved_21 : ∀ j : Fin 5, (A * X) 21 j = (basis long) 21 j := by decide +kernel
private theorem solved_22 : ∀ j : Fin 5, (A * X) 22 j = (basis long) 22 j := by decide +kernel
private theorem solved_23 : ∀ j : Fin 5, (A * X) 23 j = (basis long) 23 j := by decide +kernel
private theorem solved_24 : ∀ j : Fin 5, (A * X) 24 j = (basis long) 24 j := by decide +kernel
private theorem solved_25 : ∀ j : Fin 5, (A * X) 25 j = (basis long) 25 j := by decide +kernel
private theorem solved_26 : ∀ j : Fin 5, (A * X) 26 j = (basis long) 26 j := by decide +kernel
private theorem solved_27 : ∀ j : Fin 5, (A * X) 27 j = (basis long) 27 j := by decide +kernel
private theorem solved_28 : ∀ j : Fin 5, (A * X) 28 j = (basis long) 28 j := by decide +kernel
private theorem solved_29 : ∀ j : Fin 5, (A * X) 29 j = (basis long) 29 j := by decide +kernel
private theorem solved_30 : ∀ j : Fin 5, (A * X) 30 j = (basis long) 30 j := by decide +kernel
private theorem solved_31 : ∀ j : Fin 5, (A * X) 31 j = (basis long) 31 j := by decide +kernel
private theorem solved_32 : ∀ j : Fin 5, (A * X) 32 j = (basis long) 32 j := by decide +kernel
private theorem solved_33 : ∀ j : Fin 5, (A * X) 33 j = (basis long) 33 j := by decide +kernel
private theorem solved_34 : ∀ j : Fin 5, (A * X) 34 j = (basis long) 34 j := by decide +kernel
private theorem solved_35 : ∀ j : Fin 5, (A * X) 35 j = (basis long) 35 j := by decide +kernel
private theorem solved_36 : ∀ j : Fin 5, (A * X) 36 j = (basis long) 36 j := by decide +kernel
private theorem solved_37 : ∀ j : Fin 5, (A * X) 37 j = (basis long) 37 j := by decide +kernel
private theorem solved_38 : ∀ j : Fin 5, (A * X) 38 j = (basis long) 38 j := by decide +kernel

theorem solved : A * X = basis long := by
  ext i j
  fin_cases i
  · exact solved_0 j
  · exact solved_1 j
  · exact solved_2 j
  · exact solved_3 j
  · exact solved_4 j
  · exact solved_5 j
  · exact solved_6 j
  · exact solved_7 j
  · exact solved_8 j
  · exact solved_9 j
  · exact solved_10 j
  · exact solved_11 j
  · exact solved_12 j
  · exact solved_13 j
  · exact solved_14 j
  · exact solved_15 j
  · exact solved_16 j
  · exact solved_17 j
  · exact solved_18 j
  · exact solved_19 j
  · exact solved_20 j
  · exact solved_21 j
  · exact solved_22 j
  · exact solved_23 j
  · exact solved_24 j
  · exact solved_25 j
  · exact solved_26 j
  · exact solved_27 j
  · exact solved_28 j
  · exact solved_29 j
  · exact solved_30 j
  · exact solved_31 j
  · exact solved_32 j
  · exact solved_33 j
  · exact solved_34 j
  · exact solved_35 j
  · exact solved_36 j
  · exact solved_37 j
  · exact solved_38 j

theorem inv_columns : ∀ i j, X i j = A⁻¹ i (long j) :=
  solution A X long (by rw [determinant];decide +kernel) solved

def D : Mat 4 39 := rows
  [3820212608117535919414453937406631455895083334088813488809278540430355868522905600,
   4952196072501539045875283886851564443068650789250707501201385231913294524382707712,
   11324466327409523912425242333849677388049815389335388699157276354445922635767349248,
   1393796574908163946345982392040522594123776]

def R : Mat 4 5 := rows
  [292505004,
   16226904504,
   21939544674,
   26115985332]

private theorem read_columns_0 : ∀ j : Fin 5, (D * X) 0 j = (R) 0 j := by decide +kernel
private theorem read_columns_1 : ∀ j : Fin 5, (D * X) 1 j = (R) 1 j := by decide +kernel
private theorem read_columns_2 : ∀ j : Fin 5, (D * X) 2 j = (R) 2 j := by decide +kernel
private theorem read_columns_3 : ∀ j : Fin 5, (D * X) 3 j = (R) 3 j := by decide +kernel

theorem read_columns : D * X = R := by
  ext i j
  fin_cases i
  · exact read_columns_0 j
  · exact read_columns_1 j
  · exact read_columns_2 j
  · exact read_columns_3 j

private theorem transfer (B : Mat 39 39) (Y : Mat 39 5) (C : Mat 4 39) (Z : Mat 4 5)
    (hf : ∀ i j, Y i j = B⁻¹ i (long j)) (hr : C * Y = Z) (i : Fin 4) (j : Fin 5) :
    (C * B⁻¹) i (long j) = Z i j := by
  rw [← hr,Matrix.mul_apply,Matrix.mul_apply]
  simp_rw [hf]

theorem response (i : Fin 4) (j : Fin 5) : (D * A⁻¹) i (long j) = R i j :=
  transfer A X D R inv_columns read_columns i j

#print axioms determinant
#print axioms inv_columns
#print axioms response
end MF25.Tables101.F5
