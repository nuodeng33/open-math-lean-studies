import MatrixCertificates.MultiplicationFivefoldSlice

namespace MultiplicationBudget.FivefoldWitness
open Polynomial Rank32 FivefoldSlice
open Degree30 (padd pscale pmul)

/-! The exact rational square16 wire is evaluated on ascending coefficient
lists. Interpreting each list as a real polynomial preserves both operations. -/
private structure Row where
  coeffs : List ℚ
private instance : One Row := ⟨⟨[1]⟩⟩
private instance : Add Row := ⟨fun a b=>⟨padd a.coeffs b.coeffs⟩⟩
private instance : Mul Row := ⟨fun a b=>⟨pmul a.coeffs b.coeffs⟩⟩

private noncomputable def read : List ℚ → ℝ[X]
  | [] => 0
  | a::as => C (a:ℝ) + X*read as

private theorem read_add (a b : List ℚ) : read (padd a b)=read a+read b := by
  induction a generalizing b with
  | nil => simp [padd,read]
  | cons a l ih =>
    cases b with
    | nil => simp [padd,read]
    | cons b t => simp [padd,read,ih]; ring

private theorem read_scale (a : ℚ) (b : List ℚ) : read (pscale a b)=C (a:ℝ)*read b := by
  induction b with
  | nil => simp [pscale,read]
  | cons b l ih =>
    change C (((a*b : ℚ):ℝ)) + X * read (pscale a l) = C (a:ℝ) * (C (b:ℝ) + X * read l)
    rw [ih,Rat.cast_mul,map_mul]
    ring

private theorem read_mul (a b : List ℚ) : read (pmul a b)=read a*read b := by
  induction a with
  | nil => simp [pmul,read]
  | cons a l ih =>
    rw [pmul,read_add,read_scale]
    simp [read,ih]
    ring

private theorem read_coeff (l : List ℚ) (i : ℕ) : (read l).coeff i = ((l[i]?.getD 0 : ℚ):ℝ) := by
  induction l generalizing i with
  | nil => simp [read]
  | cons a l ih => cases i <;> simp [read,coeff_X_mul,ih]

private def rationalWire (z : Fin 35 → ℚ) : List ℚ :=
  (wire .square16 (fun i=>(⟨[z i]⟩ : Row)) ⟨[0,1]⟩).coeffs

private theorem wire_real (z : Fin 35 → ℚ) (i : Fin 33) :
    (wire .square16 (fun j=>C ((z j):ℝ)) X).coeff i.val =
      (((rationalWire z)[i.val]?.getD 0 : ℚ):ℝ) := by
  let lift (r : Row) := read r.coeffs
  have e := wire_map .square16 lift (fun a b=>read_add a.coeffs b.coeffs)
    (fun a b=>read_mul a.coeffs b.coeffs) (fun i=>(⟨[z i]⟩ : Row)) ⟨[0,1]⟩
  have proj : lift ∘ (fun i=>(⟨[z i]⟩ : Row)) = (fun i=>C ((z i):ℝ)) := by
    funext j; simp [lift,read]
  rw [proj] at e
  have ex : lift ⟨[0,1]⟩ = X := by simp [lift,read]
  rw [ex] at e
  rw [←e]
  exact read_coeff ..

/-- Above degree four these are the binomial coefficients of
(X+131/256)^32 + (X+131/256)^31 in ascending monomial order. -/
def centerQ (i : Fin 33) : ℚ :=
  if i.val < 5 then 0 else
    (Nat.choose 32 i.val : ℚ)*(131/256 : ℚ)^(32-i.val) +
    (Nat.choose 31 i.val : ℚ)*(131/256 : ℚ)^(31-i.val)

noncomputable def center : Slice :=
  ⟨fun i=>((centerQ i):ℝ), by
    constructor
    · change ((centerQ 32 : ℚ):ℝ) ≠ 0
      exact_mod_cast (show centerQ 32 ≠ 0 by decide +kernel)
    · intro i hi
      simp [centerQ,hi]⟩


/-- Exact raw weights in register order for the square16 program. -/
def weights : Fin 35 → ℚ := ![
  139/128,
  139/128,
  354513047958231016347734344197795/324518553658426726783156020576256,
  5153020389513233654970349364973309/5192296858534827628530496329220096,
  614682681661611846390427167952685/5192296858534827628530496329220096,
  -19638234510801934206491885625149/2596148429267413814265248164610048,
  3359691960638934116496219608709049/5192296858534827628530496329220096,
  861450833663308843138055728163357/1298074214633706907132624082305024,
  -25857837159050796603437917168881/40564819207303340847894502572032,
  -271778595752505404276637239897957/649037107316853453566312041152512,
  -1206290350440314798728544278714997/1298074214633706907132624082305024,
  3072324514875654635692480572853993/5192296858534827628530496329220096,
  2429081972933541407764583229425417/5192296858534827628530496329220096,
  76730953959340924041649071429609/2596148429267413814265248164610048,
  240750151763418053212641508211655/5192296858534827628530496329220096,
  673769029142143135799662713543793/2596148429267413814265248164610048,
  2934015727356491505972073605752719/2596148429267413814265248164610048,
  -1539471123158252327908223532973499/5192296858534827628530496329220096,
  -1541016753042870360540833518026293/5192296858534827628530496329220096,
  -1140221238025745392649051979600643/5192296858534827628530496329220096,
  1667176348852712934763831058203643/1298074214633706907132624082305024,
  1378698147073586979597683239745929/1298074214633706907132624082305024,
  -6735139657798263066715818214029/649037107316853453566312041152512,
  -262662818790720519228280276362499/5192296858534827628530496329220096,
  186174066090863988109390839053/162259276829213363391578010288128,
  41088654880373850147361731013671/1298074214633706907132624082305024,
  -2221744044923141810021938258344475/5192296858534827628530496329220096,
  0,
  0,
  -129689436517678845453156874653398784971288149143684105860171978660869240608336963008549519502651958917298356341360689961269803589135530987985877310043319879192593908035686224899013278003803775303743450458977708136903884193997448291353179038262726827413581891427846152115/20499606907024052952487838056495865537015603166466283786984071111464931851958392482722956712029522954545859346278668386297928951112976671329967471831556777219321963453753322419656210882388428718554610926503229074261704075553498643909941515351229627858587121017517236027392,
  82010126812441216706156638907865687109087895000853830326208550629145676711055525447520410860667616502421217464484243973373887760217784146239237642651795638842425815402614814976752217825151847375677755460253751735455102096716143946191359141739279406075836498896305547/1251196710633792294463369022002921480530737497953264391295414496549373281979882353681821088380708188143668172990641380999629452582579142537229459950656541578327756558456623682840344902489528120028967952057081852677105961642669594965206391317824073965978217835541823488,
  897513421583891942500002297590527466656910859207922568036967494645256426284112426545050718030339385248300956030941167884571137267882321584273189604748455721382427787460340463186378062749265029343708447/2970205782273748577979526275390862640749177927360531847795662578041688892767385454999221953968425268064771734693113368317193163838724225685596250982459847771109224243206399606617548382800859117022871552,
  1366938459023220300267062608980625/5192296858534827628530496329220096,
  -1347431719820110108655777233358671/5192296858534827628530496329220096,
  1]

private def values (i : Fin 33) : ℚ := (rationalWire weights)[i.val]?.getD 0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checks :
    values 32 = 1 ∧ (∀ i : Fin 33, i.val < 5 → values i = 0) ∧
    (∀ i : Fin 33, |values i-centerQ i| < (1:ℚ)/2^97) := by decide +kernel

noncomputable def witness : Slice :=
  ⟨fun i=>((values i):ℝ),by
    constructor
    · change ((values 32 : ℚ):ℝ) ≠ 0
      rw [checks.1]; norm_num
    · intro i hi
      change ((values i : ℚ):ℝ)=0
      exact_mod_cast checks.2.1 i hi⟩

theorem witness_square16 (i : Fin 33) :
    witness.val i = (wire .square16 (fun j=>C ((weights j):ℝ)) X).coeff i.val :=
  (wire_real weights i).symm

/-- The intrinsic open ball of radius 2^-80 contains the displayed rational
square16 output. In fact every coefficient error is strictly below 2^-97. -/
theorem witness_inside :
    witness ∈ exactSlice ∧ witness ∈ Metric.ball center ((1:ℝ)/2^80) ∧
    ∀ i : Fin 33, |witness.val i-center.val i| < (1:ℝ)/2^97 := by
  have close (i : Fin 33) : |witness.val i-center.val i| < (1:ℝ)/2^97 := by
    change |((values i:ℚ):ℝ) - ((centerQ i:ℚ):ℝ)| < (1:ℝ)/2^97
    have h := (Rat.cast_lt (K:=ℝ)).mpr (checks.2.2 i)
    simpa using h
  refine ⟨⟨witness.property.1,.square16,_,witness_square16⟩,?_,close⟩
  change dist witness.val center.val < (1:ℝ)/2^80
  exact (dist_pi_lt_iff (by positivity)).mpr fun i=> by
    rw [Real.dist_eq]
    exact (close i).trans (by norm_num)

theorem ball_meets_exactSlice :
    (Metric.ball center ((1:ℝ)/2^80) ∩ exactSlice).Nonempty :=
  ⟨witness,witness_inside.2.1,witness_inside.1⟩

/-- The same point also lies inside the squared Euclidean distance cutoff. -/
theorem witness_squared_distance :
    (∑ i : Fin 33, (witness.val i-center.val i)^2) < ((1:ℝ)/2^80)^2 := by
  calc
    _ ≤ ∑ _ : Fin 33, ((1:ℝ)/2^97)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs (witness.val i-center.val i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (witness_inside.2.2 i).le _
    _ < _ := by norm_num

end MultiplicationBudget.FivefoldWitness

#print axioms MultiplicationBudget.FivefoldWitness.witness_inside
#print axioms MultiplicationBudget.FivefoldWitness.witness_squared_distance
