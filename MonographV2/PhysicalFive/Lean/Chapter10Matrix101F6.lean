import Chapter10Matrix101Core

namespace MF25.Tables101.F6
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 39 39 := rows
  [5260856745619467129847323302185559794631119016085260345860262961160321982051385344,
   11760776581165451385484029395496182386307949631642413999439142177210800491396022321,
   4168313556691765500909400405882369732227950027387842100832202162916925335543971892,
   10914224651781257059644611247512495063542729865318272571993579569636838940053234731,
   4301907699692554604382752808888706107762925515993024804099139594503338933385953280,
   764227825688011523449946949119227319648563781706321134056937347001400525952257754,
   2169485294515052487401318034295242399174365342369264294936982891111534267062198023,
   4338637769737588545211603025742378026691653620657971097853674180933642338138874640,
   6058242109340812167880878803603128458557537642106613749876170062717720588869173248,
   1634058025443553165761082683689709704748593998050809388085322306733623920301595652,
   6373204511210753264054640372831558598862771809140368515205464431918434829609133353,
   1574859788232839236457952082687093266847331803638847769764328494648348903238796341,
   8154542136623404301600900436636929512569513209783433687279796707548819919816622080,
   11077140090678824474390600193042023020453014711013570393269033535565137245617974465,
   60937128125099846697661237806800618546788898619459556356446233158476003387940228,
   11900845028566052229632374063297117851594920291963389870071058704768580124276214474,
   2575216065424738229701010279210954876246505149106411140276985169203571862211133440,
   9671881686447423098125707366833476989709114807360951250352966125577221294450460056,
   7162442708984065180102745923561236787416116807226452910073957980768224694428287323,
   8261997151262428057558615289060147563731986014244508792613124849385624303689946819,
   7129087350169230598303112104602494175313264890105259331272332277642052167335411712,
   1110677719964812115565221192127353489171222063951903662146233337424002493682167255,
   1029160089142149110558322750816107574757954202211130179666365666928156212072450481,
   8972497410821163945669403035930340373830033869718335773659124862228366396908275932,
   3814654587834192764439123533775855451648105146335194100496249464135127221703540736,
   10441667439064238718491923822922922250118426766576154725784521069754394019860407322,
   8239765070127434621661442593271244482834740629076102667952145056343597178004970785,
   5773856737729534909297561820553770622548449560950434565187119476970632659641717449,
   1546055975496646051920103290886065263224019087756412411104643590592006941214507008,
   11219790278738990071764846312849789102059165616697031317815538047844590577649521322,
   4994807561340871446941627811608193229268802854665483241011467150706117964035710998,
   6819690887720974645666636733071683020926189016919489946471229857613756533759878410,
   9303199617682932405111387372835839985223225306852278541009452237307115547150778368,
   1153289208803669306418767010686531562218569047269780334947235977583611480054487650,
   9064204745497111777757136706480089426753974399631535649896590957415640950600904074,
   17608728391816,
   10512069029320513485333468303028723026551262287885512965777611242621430860466880512,
   385,
   807403520]

def moves : Fin 39 → Fin 39 := ![1, 3, 2, 5, 6, 7, 7, 9, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 37, 38]
def L : List ℕ :=
  [1,
   134,
   16484,
   3653678,
   332391325,
   57735792448,
   4456111041332,
   724562237197750,
   72057594037927936,
   12899029466359629343,
   2032147871347025751080,
   240023898669439719560864,
   34454385859016931479126016,
   4229033184255416580136315416,
   432395790925086762381473132063,
   65198165912057211087939803962258,
   5277782752185976133688884669186048,
   1096196639045087990656596995106573397,
   141121679774431654635191824684498938826,
   11549364111550290105411972298989150465242,
   2039112955370439110417152513260933259198464,
   264895158829557401859257135119532792058798891,
   40563144940506273593665373176468501310070661761,
   4013136529091311932188776783914287865173918493062,
   460251981646277938117047425517433998675232342147072,
   54076276747589060971132336098465765043601062084788402,
   8645040796466827687559263205203429143745797615005135311,
   1083574783234002659175701943162558347891388679569659139670,
   105389910673224697214145385050075405180743376396719480635392,
   21110745857711029754932912237224157867952831162964166098556489,
   2510311946727754945788250036916015408585000766824167504736246931,
   325985391782202256012197741264502167628780830361879093390568025115,
   28477492527928525338563590999147207886227960478900663373112929157120,
   5160597042989497801961945341751727272902095921247750547089823391568898,
   516057900535724906612040175027681132511341191793404601177872693247353627,
   83807908278782712503638317728487583006435370855816255214253516492160762847,
   12017829572683995631802796000110488377198548143626246413176941564096751337472,
   926422275929992456450225929638037236999325165887326597332917757875505832585249,
   172310634308209123618307697001422365368176292808753758546854921638226141198155776]
def U : List ℕ :=
  [49,
   9216,
   1501469,
   168586368,
   7811892864,
   2666978041600,
   217984250170801,
   32217730281597469,
   174900287097537863,
   461258339848560153144,
   102453244421560014193328,
   1380979643701716191757385,
   1185130064277519895591121242,
   7486197909778699507962319411,
   20409010984799369722061514268205,
   1085022511459732401633588681479512,
   489415692797964355197164597573279834,
   47194469991899841977361565067606546483,
   8551254226518735437241378010038544131267,
   441194285026929541906477524722064045788331,
   108740782146928442514076469041068080329270614,
   2680797522186003641144758755760375675194945972,
   199180663163356069285098269275189222621364245636,
   138330292675928151863314716317816884855559685543254,
   34305652304010355239754179252503621761997241481210135,
   2334673066539550168204008030320393333960646719852437023,
   121194432921601611477164618660876434843782868388021838495,
   6526046658696743950382391848939819513393988996423601936288,
   751815644878142963364063102232908602665517300189532680103826,
   585578721145852404046527483434641029141556147275019200291199391,
   133641567429904385329728246535029009578922135199911137786251757343,
   16221942488750477377372809589074667650159005358455450950768263469613,
   2144021103838013840121530660122666282870605764888777689283870575849653,
   115966851891977475117226910910810518274537169808832035241943603478605850,
   10481117952485340259572973417389656128067471690629990093266842890561458857,
   1583094970052367498773332284005228348185330055831315383438471884344770081193,
   202636156165410471529077876306937898834311184473672255328006964972198704865178,
   82107373692536568038407369697639441831022405164813511445806825043456552485684295,
   10198101350642018704929072662878216959479326986975875182363563534438936752671642666]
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

theorem determinant : A.det = 27 :=
  det_value A moves L U _ decomposition (by decide +kernel)

def X : Mat 39 5 := cols
  [4282643333618101140985863656650500112739052974890285314722180703477423579590576056,
   2792088355238113341437422048799627317865316630413268008326090415618554922860240656,
   6085190208079380814581520504804120492428670374485447270270819445310751320177729546,
   3970448044907015890634306785408462133384413070760380655983548392362017251727778528,
   6593318146420056357216126295802952202499338535470214073960667912480499834596986760]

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
  [10512069029320513485333468303028723026551262287885512965777611235415671456674086912,
   411293500970947126144524138750859448694815070602947141830016617458973232422977536,
   11324466327409523912425242333849677388049815389335388699157276354445922635767349248,
   1393796574908163946345982392040522594123776]

def R : Mat 4 5 := rows
  [12486880259,
   14529831216,
   11440587822,
   24632379180]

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
end MF25.Tables101.F6
