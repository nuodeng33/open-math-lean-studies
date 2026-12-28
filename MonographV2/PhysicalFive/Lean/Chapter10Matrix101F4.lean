import Chapter10Matrix101Core

namespace MF25.Tables101.F4
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 39 39 := rows
  [7727691414731251424562154847269581341993952053640488845745936173842360822929555456,
   5456128906372059177059650034825979758658361899918430089994924217187522448072081497,
   8506348387878579416985700414670455618042506086151613726165251328682104218964459540,
   8068518266684974234695945833530990166129494514888944080025353652368692930656627600,
   1260744267963682047778084349598584597830581496879479838731038863407227159873323008,
   11036375646108805851874107431314109795024119975118367055810248439240406470545262380,
   2389953432422902659989690162632333686558763584344595533656465296083400738516408366,
   10746108819773717570356791141365887433632698482161645594545801258470273024841532424,
   2873496486957667528950982940394298907733939772685866727819490410317761516337627136,
   6663140045198670165397391075350390394223450641618321282597577427414372048449197203,
   9516264981468464068918550031292253384699293248906920832364627064212156487522782465,
   3622990262662488129612707911208482626480680018691415392456590486169832104403572703,
   11403204992265547480404607978182368169736275012454936883783233041703866425585696768,
   3835039661420120347820362365662993284389117230586852019616863547724119005869812889,
   9516055966887391126185394138466203473647888508286151806699938547302309916335959651,
   8344638383909597229976706182366374627372838193127748725209495394258373664436207678,
   7548717882345943455534231324066095865507107805453389621133080593273824965686198272,
   11932143268359835232802116793558539988631059257861838657626149666244103750498323761,
   8937303852813647959602031779890632901494106071587486978780510326003214562334419113,
   6842849305569880717089340758307836658652690917019160067042137334555274220229881665,
   8798346108614380871529311931317612588115723109156496449292626032256758565811781632,
   6122159342155857053499414082182692582083708604609789177950828759023956080075335230,
   6204603309693233814653308248704137855799744837648976711161305272313812498848320050,
   8703859763790590468791820613231695249656688001636955197969201094066419739789536912,
   9414360023350803975123016493354291978988733128293184214590704529624453042822709248,
   7082770514468170521644802075109619370996175362445080250288983750551335108002540427,
   10578765272721221766343366859668200652251841337068353210317303917249972883757735201,
   6642760575366355517992015320936697355976311409550781401436224529632476846243599049,
   4816950912272353940245136464749861915973548767965583097873880128518675331754754048,
   11308718603273248909850349242973313692771817636111065879831638396590110543971160746,
   8717754814499061765491291438539350321174407070051667249814391360669264763151638550,
   11267033451147815079495151125285368185754582587957412730098716744189684016970540298,
   6295384307654406912788707478510127217753795052044375466722975504067477069092618240,
   11575503576876025424103544229348512772275693827054756223010734198967856452685847138,
   8825209873311291150402886193422157584944825151281653525719150504023308251024076170,
   17608728391816,
   1191269014073509018517698293769381195994441602240110122857433560320455576970592256,
   385,
   807403520]

def moves : Fin 39 → Fin 39 := ![1, 3, 2, 5, 6, 7, 7, 9, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 37, 38]
def L : List ℕ :=
  [1,
   195,
   16416,
   2752608,
   415548813,
   48116378303,
   4446575685806,
   928833321441175,
   72057594037927936,
   12899233719950417755,
   1680289373635527839146,
   236474653188782093166131,
   33094344311950473657581568,
   3134302013310574823465657512,
   376857728038662544306638907409,
   60606343479239709321126042746959,
   5453294352127751882140830843011072,
   1153852556425000639882688164654124454,
   90534195530480784743302576765427821573,
   12764307385508053169370580324011101739395,
   2336483916830844228639249151070113349238784,
   297714791743494586966615921188327231541773519,
   36503549063219977676362790684778228209972348624,
   3521322844764030270596977410520566410135726983106,
   661519446356596577107074261124522843426856565211136,
   69842616586077195496203573055904184617814973529604282,
   10847319605181528944553438584901278172620875358179844681,
   1013470527683815963859247451531844750384113134705320905124,
   167947745961072251261796642862188986058326372325786086539264,
   17187723566997868428275152324577953760455327907264544764250543,
   2061256986149125375022350436765765225426075496460862923136182543,
   223025026848175953773127198185806901001446096714383026878847685392,
   37636178209947890773484294776150780120594578548828292507339885379584,
   5995016336458119162220107088573910740482061723746342545717002198195020,
   759851155698385678401817820708869844235436452502897986001209301440583184,
   59466183316209226868227114981592039806365102516951975371252368805736194251,
   11233383430054865299881279722761162259866183716329466329497853460903427571712,
   926404191425469104240630437287998678022506749189775221500254057382996041499562,
   157488480308530664304487161490656529922212066723247539722667929638425624208998400]
def U : List ℕ :=
  [89,
   11136,
   69902,
   181814528,
   11404320512,
   3103311239168,
   393360140688217,
   47912433694426638,
   168143971406252871,
   461264533316489321272,
   48146020300735433130800,
   4385524549215122726028204,
   397490359712584234670382808,
   202181583177383189554432891955,
   29644537492189688611881297053599,
   2459015613798398732134521783700952,
   115468296950574666329002950461547736,
   20743572045083872747479503157102207539,
   5904527917675076588112755429946479988035,
   1019787065573544605727026001493148640284203,
   24566688265958021135195428177465138245511254,
   6897214827402762602413820882893795998153563444,
   930825421395460227583823119667266875692350353924,
   142213519975993013941740511981253098290598819108950,
   6179942123634467704529738726874343127379844799047868,
   1444029617915453795540925345245341061015872456681549723,
   34466773300527831070571229406509406379500215290905354568,
   53595978041052952759611909214010725729936389045507872318015,
   7086384533994543077495249495198967763272220000499697410333510,
   188626249479930197946961533910789796805762072799456100452787227,
   93134673113253255443058665029026818079065279778867558197219903816,
   4473670796962106562276452085787470198307631831272099849050159583533,
   2355354149500943414746969212818750029137213127148177760003963957047349,
   219082497584381629741249505211442612090517823581552800275110506411625626,
   17988287470667082163962869801894316986873057608915608920825391036349750953,
   1583094970047069959048514784274229966648310508543930278343201284100301556521,
   202636156165368753181557176889570447607948552766510675670825129293142012669594,
   17743069899151736805470243592542505132170796768432117541370913829344889780324376,
   8239777090080249428406483822382975338872998718356227364321433841021580163368720650]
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

theorem determinant : A.det = 83 :=
  det_value A moves L U _ decomposition (by decide +kernel)

def X : Mat 39 5 := cols
  [4943443715557732597203930773981708321433388647555669945785306897212917555974816720,
   9382083665835146106480487664884127169315688749593389039723516096455116122949754515,
   3276064499224926393184641465941402803842673896353609579171582297508570783495946716,
   5818106015347547521138165603187627542521169317402033249178109246670528751663096419,
   532075791216319977964307492466102358692069389716724538260852331361339719168549725]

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
  [1191269014073509018517698293769381195994441602240110122857433553114696173177798656,
   3996216583758256536458281834619837075832053795851179004491623418343963726075396096,
   10129491966480420775653989768560018179004069147585978078270074087484259137883209728,
   1393796574908163946345982392040522594123776]

def R : Mat 4 5 := rows
  [24843988515,
   25505569317,
   15219722521,
   8496136225]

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
end MF25.Tables101.F4
