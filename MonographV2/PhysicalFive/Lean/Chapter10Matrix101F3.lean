import Chapter10Matrix101Core

namespace MF25.Tables101.F3
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 39 39 := rows
  [11324656874799241722294529572125167808851265765484394499480995382810534508626968576,
   175083300436542136185503893561803464378741996656408807361196430205615207082426426,
   3524509540532287491913057138558326183730872739418250611588088511221376832316407903,
   8826261698653971340671779426685273266473569489928846304019535428446831959373029549,
   2162069890586951312955161145861159490597718889042068950645812760900199720488534016,
   4522375873974345962119626285630821473159486967350079784573659045828935293261042268,
   10408324027928574461205879729747726638957165383528515867720817653615737865516230922,
   7475213882998009692492713286488828474347677299201476803326459857107484212544988229,
   2321399805474143909171396113303779875839933146963504883558193194550453149770973184,
   7603371809805677672239492158808039952135661119008537475336843737951794100176314338,
   10282345443862548062145979652122400931548459774307285652694559728006153821668842515,
   636480697053628688801780837252368500464486302084998964495831652760031465416017183,
   11901574144342956385507657662773434543184945335567701174076199541250793716624392192,
   8588073340433475537565736056304630512953134822598458064095776365708912133167721656,
   2995571837755641507091478614989054799389168883842044631479778603206731879833463395,
   2615245808447191968215331433036608716730290259487394459279071617829215182406179273,
   9555163204650158489833869268851210128267282970915845285625820064684026805748760576,
   8978055487737424455149916747865046222560495515932213318353772728744332083907297832,
   9923852453115581845366401028936124308110504540738915765437610065427117912275552647,
   2092594636698221116651005645542736436886232638353531913879641025004983353219163685,
   11937701232016497561853168107133542235854392207607093520806975731057125980180054016,
   11231832656020146125154100206159300948242376339117557164105066314019120191009485127,
   11758918246228817131543155784891900389637637014788942141760374049869781277288075326,
   8211048631996572677558882096612500771919891837985631641076458098779286926787784717,
   10443520112492070320047715612341608600451786775104168516278698712757767792993763328,
   1488623099234950488343959180490879589878784353767501980795906392561890099133505697,
   10378676542519139425194653768616809394750176387574872461596000157875178888028495137,
   1827662336521798829388449278278180997573797507484711797208957867290049534360965833,
   1597930831474963707469863247413701286636440290551885979376601896769471538354192384,
   5637685240786450922782824905808323873560980038328558708929803465442027267737588394,
   967095529310064864190520374366894344276659571552180829421610573712938243594838038,
   10908541142869084138463775355698470423040858715432589543832556064101184967605298442,
   6255551828956770141562998894157620163936273474617916180460010264344929756667445248,
   2015708689443200329933523707031239099909723893059471255913116063274548469612730978,
   2252850888201223898160997084329031935193220821659895110839538035734159012661308810,
   17608728391816,
   474284397516047136454946754595585670566993857190463750325112200143457478240108544,
   385,
   807403520]

def moves : Fin 39 → Fin 39 := ![1, 3, 2, 5, 6, 7, 7, 9, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 37, 38]
def L : List ℕ :=
  [1,
   135,
   16464,
   2375705,
   396628643,
   57082687752,
   4455311626648,
   840457001296925,
   72057594037927936,
   12899145361987380520,
   1509721615094155716240,
   254690246382539942712250,
   22365127662870639732064256,
   3126693699859548340919013727,
   523387121709031388449074602206,
   48355737462311074913286409601923,
   6698674453814988161359605858828288,
   1043782640776738456915735632562789415,
   95322863728872170659859591678940127307,
   17080431179852992746660129417437125630799,
   1841241007053387020751667437632541111091200,
   249941067897562829628422025782545569195105761,
   39370783392920932278333802040736862304441210383,
   4880543396583713256602335398518068981548508647392,
   395543202979628565888189222538190004320440772722688,
   77122430755891806697988416878964060588530898804146369,
   9914249178424312163300355061552204958736411051170087489,
   1143461363720184701845096741720956726434998815468360337027,
   174603613413051500285217412808124878789884607655865512624128,
   18119872005689040080234592610427116671456425464477203836536494,
   1659511937104351718920439676589153588381938490841022920962534477,
   249392319335829050773928438379883343497561660646394384770795261219,
   43612714729620265769708814990774140283849914180566073812931710025728,
   3741376456365423561139561830875283107766922795885756439293222847990440,
   764342226995043960221219728915134678483176924080397470740503592602787619,
   92394602794072159341540904683533534965865553328782075539539408854715837394,
   8270667406511898768482155168150683378342892066958592782077032660741757337600,
   926436336060119872835548114549126123779289612361559628717465535620083774543158,
   131548089316981963051098652944952110071682427275735474510685919931192612210343936]
def U : List ℕ :=
  [58,
   8320,
   494116,
   105811200,
   18077455872,
   2741154425088,
   255212516379834,
   23803962447382180,
   199105551151502407,
   461294370182275786936,
   35159539491568453459248,
   9534975167974312163693391,
   602744787167750161015757248,
   105207402578763589781858560819,
   8698394710481127874212621524033,
   1329834945073066376974403764509656,
   94082695470924507826957924334830784,
   3362012228662615588119854303450460467,
   1820125444946517870911362397138405671747,
   1063493472275644755292043977930028391999915,
   114378531284305538937804909539547917971811542,
   9875770086781152714931235298609084646596220852,
   1531172777646667731758178761200135952463504675460,
   202382234840207315485572542822612866334164652580054,
   4529342919076407109603639915739177703328995217154891,
   4227105906705687521192824738614242249587757702636775436,
   585875007317670037771946332090016159105358683259909295434,
   25182085480832027956344940564515384093699258812464789430036,
   3358658063226802005502909386564305060689985313557110314879179,
   928349316186182168772088061978396675776368783241855457951745932,
   48981201780191444411505762864461233136043651979081514328409723338,
   8703709019420918757935405574246612395506918437201300823144690500525,
   2360343143431683431068155484315556656427139821387681843633217948325429,
   139858729095304402221304070296705800194246008501832849625160842629931802,
   31038185458050511425396493844288513033517169387563461301760640609454403753,
   1583094970069437407831153022000879094057411948955337352653887015213235019049,
   202636156165351643660419142713755575676600805306478233235347204189437442003610,
   69999516016852488276580925182431616565310052042405246405688864622877289650247065,
   3528688867390497810304322424464320335160165247546861828696989271691333860743070944]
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

theorem determinant : A.det = 9 :=
  det_value A moves L U _ decomposition (by decide +kernel)

def X : Mat 39 5 := cols
  [6450664896344620300370345969011208186167638746172353812784189160025722419541383851,
   11530239309854025910040929196979020199519861973526270493857769174530240170429326423,
   8482859280193753230744816623406630614862286762551747126923094551793540357977772037,
   1468731137463207203748081201180734734033297470128997212753563219364057887825316268,
   7392483053123402861336570960119711016649799417992380234677476506529135468282779831]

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
  [474284397516047136454946754595585670566993857190463750325112192937698074447314944,
   5217128372676518501004414300551442376236932514165693111723664184123399764998881280,
   3557132981370353523412100659466892529252464817964219663390461619195109899520442368,
   1393796574908163946345982392040522594123776]

def R : Mat 4 5 := rows
  [20267751477,
   853574219,
   17335960774,
   10744322759]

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
end MF25.Tables101.F3
