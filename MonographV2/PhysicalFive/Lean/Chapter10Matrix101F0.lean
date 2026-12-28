import Chapter10Matrix101Core

namespace MF25.Tables101.F0
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 39 39 := rows
  [5486882903810708323334643963835423640673998639249942643151108982068681662969937920,
   11319840305349751313306646438095008953095710073585876561552988002439768474327908401,
   6938060331248368822940911328566305442556960196050161198042261006527130957078020100,
   6297362469710985582713303584258251357334901245395055822693116072012010333546179736,
   8780745711391945043366478238966564347374989152554435197669313616713770225408933888,
   3352412604320503123561223859705538001470103893248606869723591603518237930979395170,
   2327888872591701102028705428857323715620590800924994668500424334934524218720038528,
   4006082889448016405020311374290357448711022464093676167512786999177791080655525717,
   6816911878023707880296116118239747125533692958120851715400491629001405628751544320,
   5933186714646628869451415997524575378404057291838356084413422893898342361493563981,
   2023127302743258499749086961273670401967358045262757188265710671054436480613846363,
   6663227357677462077716736064598419472524985105128961313948591598777788077647439675,
   3043942486045216700386171685800511342254001985763217873295796752524161442912403456,
   10849261259059786201798044105299358177210779684915388938430170916156200408829127900,
   4574049598238735896436701518747711722782134235573485140749651029619298869248071466,
   1719478206107313879519124585583954362891125476230292111607033769239502969092070937,
   7538528178493059630336957043610940467920548090536615865425570828837145892427399168,
   10324022733031987910758638974207540680895475146651109478594354988801786024343449477,
   5577480591503681218051651966595965884690853546685109901276342547356008406797292078,
   2869791139659087480989042651976638705537334720881382004247285844569247187986687265,
   4576103366664883121604219477527491541489873943785981963115766956658907002378911744,
   403882807260234058701266925856432257890897870030042064476518641701486483821599302,
   5419996113021179265973813916545607860502552144242041808647786412376617530164199684,
   1614604892325143642436424882462215055444477326611813261260880942065359990087687568,
   4904026563378863530984079453697887816827277471779809253847644715699505364377534464,
   10206377913734012209393058995761370069143953347605360769881692123024267152853524777,
   2876275496654948479646233029479066004565251305576311540036882884735834195437297304,
   2193565338511718144369352299221866408614979434168484784971148517481587070552398394,
   1989771261454041712783227417203778216610503518801158760008647297337476960233717760,
   9808053126757631017164655598826843439240184834467314790448670806594822614278811351,
   9540341816440956079813872634922573887249774259741111197139648386808239243295907862,
   355713298137035446138585989423428932134891788993059164914238354077204976852608266,
   4785455463999803724465342065079654503106660210760739498674439684984744088847777792,
   8181405857151813103851447476782418862823273156946389816012322318336437938420767330,
   5691412770192565696697525339389803449070812461957347389578284054340455985437486474,
   17608728391816,
   6521410465845648126255518096368660854984161139970848476366267508471146354994839552,
   385,
   807403520]

def moves : Fin 39 → Fin 39 := ![1, 3, 2, 5, 6, 7, 7, 9, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 37, 38]
def L : List ℕ :=
  [1,
   214,
   16415,
   3047511,
   354804224,
   56498636368,
   4454896904398,
   806996022412126,
   72057594037927936,
   12899111874482892560,
   1288710185461139663178,
   199576741656279963637276,
   29014219670751100192948224,
   4147563258288205404873965702,
   391678315274061277036307039945,
   43170909412660216512732658921489,
   8455074594487847783533479173554176,
   953815066615432077729049788407142848,
   122099359951883679917374263809142010115,
   13478694064409274830675563753938694350671,
   2434144547242948416282585032892989860478976,
   236619293356743875511869482614334763941650392,
   34566517579006593341010898971023965055466924575,
   4362102609041583359109428194908527784597342018327,
   483793540008558695635013972966027577907698678628352,
   78986597365168974849241936726896351677797039633471144,
   9726742106172121628679329455361035380586837638305534677,
   990537848025708106762474327550049835122589421079294730208,
   154020134914588033671977860212105353197095000501675395907584,
   17446583211206381021396471666272209748035626720307370206093867,
   2845335839043892741775427155250264787426658230567247374151491347,
   236381546116399159460721557280951797686562983072844879249586399003,
   45372606176669857246226382138477150353758447338266262986838272638976,
   4954037562889231228774751584507810174530017184700090153180873254920066,
   505503150641468452704825590862839140623341738203769976063627932540873371,
   60363654903395998550014544999790740866058480417629589731667457019343986143,
   8224318395535362892452241011614204451402374059202573530116879156729855606784,
   926423601995439181877332942895196742663426360780353515187582783883687661571233,
   185275582038113805989948774146868958694290276266154812383062277704840867819290624]
def U : List ℕ :=
  [49,
   11392,
   395660,
   143419648,
   17083410688,
   2240637251200,
   216038504944305,
   52408739844071180,
   185596295000599495,
   461292118853090983992,
   69396653145429924807088,
   13815433078218211550871759,
   1775369183811557075062399313,
   90787315332326417305621606579,
   19183790372821928347826846485256,
   3386696207446062942425018396353624,
   511409072515061801365369562794598993,
   33649837821134165200941072514547762227,
   8044131880058335927721445118287509889347,
   900905187175799179730775772758195480988075,
   62291965899659974737686158739427360131506006,
   12019538629379465515416249355939632208776587316,
   2182309450000184240500841315795214391651401698308,
   255115561350226246948152419226555848248616863911766,
   16256309534952983898850741813130966644928866016503313,
   4424378804206025414095790990363985136125064854811689997,
   42929089118422288214552665913904156989602228569937812371,
   9107322445205938544179184459401746515949312013913562291675,
   8349507883272997822013731432675101312737969705039620651589431,
   1295020635731863728023127101696924808248710412995170672698693901,
   148837013639352285625181017158129436658970072261873202999429840915,
   20796808479315463655127881038097890319755339161593589017812024126509,
   1768971196455214753897111972498812692193347949142225735753029325713845,
   176901371860853201991986159778353874871918483960161202929330371124990490,
   38175788000287913847965232446892617991916845522872506433845520926124633385,
   1583094970174156231486604192993883790833504054135926181923565260428398221737,
   202636156165429694465107949042460746387736563739206536383734759516559741305242,
   82625928205513788990909593563636455118643985412821283447721732643949291093387999,
   9379835572715622099107033821689740926846976720614681371765903469768889990379967656]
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

theorem determinant : A.det = 80 :=
  det_value A moves L U _ decomposition (by decide +kernel)

def X : Mat 39 5 := cols
  [11630501973418780915013252202491258630779049916547598704960344898856327164818113488,
   1039770752831720502982486556675607653096136879696213582387914336235794818207587987,
   10637713680308589456697345522786453658812635223577626124069191938072850170653721052,
   1917296511863716373628150465872471185528311425337144428475022370347107179113816675,
   11417289494919216669771546664955594135790901574641763936866186330166222441255887709]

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
  [6521410465845648126255518096368660854984161139970848476366267501265386951202045952,
   3675704080749365307525837352389266502502157200017642892010636726617124330318856192,
   1137541484667394303841161487516885333457834451940594537710025128741641045072150528,
   1393796574908163946345982392040522594123776]

def R : Mat 4 5 := rows
  [5837150654,
   18082640032,
   7819354271,
   20548791575]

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
end MF25.Tables101.F0
