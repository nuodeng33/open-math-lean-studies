module
public import FirstSliceBulk019M00021
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell3268 : ℕ := by
  run_tac
    let w := short (thin 10 0x114001d2d80ea5d03203d2ce4410d30f21a97342b3f086a6bd008de6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2963 : ℕ := Short.expand stream stride rawCell3268
def rawCell3269 : ℕ := by
  run_tac
    let w := short (thin 10 0x110c01d1980e01b9734e004e3ed0d4a321a62f42a36daea72900cfc201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2964 : ℕ := Short.expand stream stride rawCell3269
def rawCell3270 : ℕ := by
  run_tac
    let w := short (thin 28 0x1fc0106400151380e22180936402502c05669c0552e00fa5803146603654c0d016ca703794b4f000806e5b53800da5d01a95c8623ed0bb2820f946412c5e84d879099046bba1c4274568506db52ce5201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2965 : ℕ := Short.expand stream stride rawCell3270
def rawCell3271 : ℕ := by
  run_tac
    let w := short (thin 40 0x2550206400291380c221817364014b6401e058093ec01d83f00734e04a62804c438128e703145e03685c0cc8f802a5c03d4b003e8cc0b4a981002d94606f2b69e00c00dca8a7001b4ba0752b90329120315a40d1f68499410bc742095c1436ba48098bd0130f20b208d4343880e8ad058db6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2966 : ℕ := Short.expand stream stride rawCell3271
def rawCell3272 : ℕ := by
  run_tac
    let w := short (thin 10 0x113801d2c00e0379734f004e5990d4bd21a6a242a411aea87100d15a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2967 : ℕ := Short.expand stream stride rawCell3272
def rawCell3273 : ℕ := by
  run_tac
    let w := short (thin 28 0x2b50108700155d00e22700946c025088056a4c0501acaf0349714b00369a40d043ca702d94a0592880de5b53c00d02095b2528625990bcde20f97a412d4484e70509942ebba98426477ad082352d0e201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2968 : ℕ := Short.expand stream stride rawCell3273
def rawCell3274 : ℕ := by
  run_tac
    let w := short (thin 40 0x37a0208700295d00c22701746c014bf801e110094af81d99400752604a69c04ce9812a1c0300252b68bc0cd1680203597c0692be9600b53481008794605b2b40b25c01bca8a7801a0412f64a5032a2a0361740d2cc84a6f10bc7da09650437220809a89014e0a0b285d4353080c8ef559046a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2969 : ℕ := Short.expand stream stride rawCell3274
def rawCell3275 : ℕ := by
  run_tac
    let w := short (thin 10 0x15d00181a4ae02d9720592ccb435d00feba00dd6a50baeaa610091dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2970 : ℕ := Short.expand stream stride rawCell3275
def rawCell3276 : ℕ := by
  run_tac
    let w := short (thin 35 0x56a0090480e21c00457403689c0591b006afe0158440152be02aa4c0ad0e018a2f00b45a0080d65981a4a9a580314d204421e5a016ca202c95806f29a9e0058104ab92940e5a1ae23ed0db2821391042803fae003758cbd20e6a241738282ca175e54c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2971 : ℕ := Short.expand stream stride rawCell3276
def rawCell3277 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 90)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2972 : ℕ := Short.expand stream stride rawCell3277
def rawCell3278 : ℕ := by
  run_tac
    let w := short (thin 10 0x11240180ccaea530320212cd5390d50121a1b0d6b39286a721008e7ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2973 : ℕ := Short.expand stream stride rawCell3278
def rawCell3279 : ℕ := by
  run_tac
    let w := short (thin 10 0xd0c01d2380ea4f0334a604c4850d4e121aa0242b41686a72500ce4201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2974 : ℕ := Short.expand stream stride rawCell3279
def rawCell3280 : ℕ := by
  run_tac
    let w := short (thin 10 0xca801d2480ea4b03349e04c60d0d4eea1a9c242b3ee86a82d00ce4a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2975 : ℕ := Short.expand stream stride rawCell3280
def rawCell3281 : ℕ := by
  run_tac
    let w := short (thin 10 0x110001806cae01a97349604d3990d0e86ba9dd42a3cfaea7dd00d05a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2976 : ℕ := Short.expand stream stride rawCell3281
def rawCell3282 : ℕ := by
  run_tac
    let w := short (thin 28 0x1ed010814014c4c0e22000932a024f4a0560600500a4afa3603001b2b69240d519807a3a00b25800806a5b52580da4f01b11e8613990b8c1a0f1d0d533ba84e70909cada1b641426c4e85079f52cfba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2977 : ℕ := Short.expand stream stride rawCell3282
def rawCell3283 : ℕ := by
  run_tac
    let w := short (thin 40 0x256020814028c4c0c22001732a014ad001de94093f481d94200703004a54404c1b0129ef03115a0368580cc7b80201497d46c03c0365b524810a330074740364b00c00d4a8a4b01b49e07623d0345f2035a540c9cc84860d0bc67a0959a436b0680a775014e120b95b402c8280d89d058f3ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2978 : ℕ := Short.expand stream stride rawCell3283
def rawCell3284 : ℕ := by
  run_tac
    let w := short (thin 10 0xca001d1e00e92b03348204d4c10d322a1a98542ac4e86998500cb2201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2979 : ℕ := Short.expand stream stride rawCell3284
def rawCell3285 : ℕ := by
  run_tac
    let w := short (thin 10 0x91401c9e80e92c03325604c5690d31ba1a64542ac8286989d00b30a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2980 : ℕ := Short.expand stream stride rawCell3285
def rawCell3286 : ℕ := by
  run_tac
    let w := short (thin 10 0xc4c01d1b00ea3a03325804d4890d49ea1a63742b2b686990500b13a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2981 : ℕ := Short.expand stream stride rawCell3286
def rawCell3287 : ℕ := by
  run_tac
    let w := short (thin 28 0x14b010602014c800e189809245024c760560fc0552f80fa5c03146c0364f40d52c007a3300b2a600a8e80b49600d92b01a9e48614890b8ad20f93d412c6e84d91509ca321b62f426c3c85256d02b20a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2982 : ℕ := Short.expand stream stride rawCell3287
def rawCell3288 : ℕ := by
  run_tac
    let w := short (thin 40 0x18e020602028c800c18981724501484e01d8ec0933181d82f00707e04a06004b6d0128bc0311ce0362b40cbd1802a5f03d4b803e8d80b49e810a5800746603654c0c51d00892c01b2560753c90328420314940ca448485690ba732091834362428098dd01322a0b946402c5e80d87905cada01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2983 : ℕ := Short.expand stream stride rawCell3288
def rawCell3289 : ℕ := by
  run_tac
    let w := short (thin 10 0xcfc01d3280e9530334b604d85d0d335a1a9ee42ac5e86987900cb9a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2984 : ℕ := Short.expand stream stride rawCell3289
def rawCell3290 : ℕ := by
  run_tac
    let w := short (thin 10 0xc8001d2e00ea330332a604d5150d4b521a66b42b28c8698bd00b0f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2985 : ℕ := Short.expand stream stride rawCell3290
def rawCell3291 : ℕ := by
  run_tac
    let w := short (thin 28 0x1e10108660150e00e19000933f024d4e056650050154af0359714b80369940d01a4a7a5800b4d200a8cc0b4a980da5b01b1688615150bb0ba0f96a412cd684e7b909cbd21b6a242738285251902b17a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2986 : ℕ := Short.expand stream stride rawCell3291
def rawCell3292 : ℕ := by
  run_tac
    let w := short (thin 40 0x2710208660290e00c19001733f01493201da9c0940101d98f00732804a0fc04c25812a2703143803639c0cc6f00202a97c06b2be9700b5328100349474b00369a40c51980895301b4b60762d1032a92035ea40ca8a84985d0ba9120915a436a608099ad014f720b97a402d4480e70505ca3201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2987 : ℕ := Short.expand stream stride rawCell3292
def rawCell3293 : ℕ := by
  run_tac
    let w := short (thin 10 0x10e00181acaea580334d204ea110d0016ba02ad6b2f4869a8900ce0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2988 : ℕ := Short.expand stream stride rawCell3293
def rawCell3294 : ℕ := by
  run_tac
    let w := short (thin 35 0x3c2008b2c0e219804438036640058cfc06a4c8156a701500402a6500ad138188e700b1bc0080aa5981aca9a5c0314ca0440d25a52c002a6901946601a54c05d2d80b8b440f5088614890d8ad213530428005ae00ab58cb520e66b4173dc82e5e90e351201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2989 : ℕ := Short.expand stream stride rawCell3294
def rawCell3295 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 108)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2990 : ℕ := Short.expand stream stride rawCell3295
def rawCell3296 : ℕ := by
  run_tac
    let w := short (thin 10 0x112c0180c4aea470320332cd5190d4da21a1eed6b38486a809008d86a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2991 : ℕ := Short.expand stream stride rawCell3296
def rawCell3297 : ℕ := by
  run_tac
    let w := short (thin 10 0xcb401d3000ea4903348e04c5250d4ce21a9b442b3ba86a70900d01201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2992 : ℕ := Short.expand stream stride rawCell3297
def rawCell3298 : ℕ := by
  run_tac
    let w := short (thin 10 0x10280180a4ae00d97349204d4210d0e06ba99c42a3a1aea77500ce1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2993 : ℕ := Short.expand stream stride rawCell3298
def rawCell3299 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d7010872014c040e20500932d024f4e0560bc0500fcafa5f0300292b69800d52e007a3600b27a0080365b52480da4701b0a08614210b8a4a0f1c0d5333884e6d109c9ea1b637426c8a85074352ceea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2994 : ℕ := Short.expand stream stride rawCell3299
def rawCell3300 : ℕ := by
  run_tac
    let w := short (thin 10 0xcbc01d3400e93d03347804d7a90d33a21aa1142ac6e86991500cc2a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2995 : ℕ := Short.expand stream stride rawCell3300
def rawCell3301 : ℕ := by
  run_tac
    let w := short (thin 10 0xc0401d2f80ea3603327a04d5490d4a221a67442b27a8698dd00b22a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2996 : ℕ := Short.expand stream stride rawCell3301
def rawCell3302 : ℕ := by
  run_tac
    let w := short (thin 28 0x1c901086c0150cc0e18080932f024d4005663c05019caf02a9714be0369a00d01aca7a5c00b4ca00a8d80b49e80da3c01b1668615490baf520f944412ce884e84509cb521b66b4273dc8524f502b1ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2997 : ℕ := Short.expand stream stride rawCell3302
def rawCell3303 : ℕ := by
  run_tac
    let w := short (thin 40 0x25b02086c0290cc0c18081732f0148fe01da80093fb81d9b300731e04a0bc04c27012a1803144e0362f00cc7a80203397c0552be97c0b5340100359474b80369940c51b00893d01b4780762cd032b72035f340caa48497a90ba84209149436a8c8099d101508a0b96a402cd680e7b905c9ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2998 : ℕ := Short.expand stream stride rawCell3303
def rawCell3304 : ℕ := by
  run_tac
    let w := short (thin 10 0x10cc018154aea5c0334ca04ea150d01a6ba03fd6b2d48699ad00cf7201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2999 : ℕ := Short.expand stream stride rawCell3304
def rawCell3305 : ℕ := by
  run_tac
    let w := short (thin 35 0x392008b380e21b004433036602058cbc06a3f8156a0014fee02a63c0ad0c0188bc00b1ea0080ce598154a9a5f0314d00440d65a52e002a6501946c01a4f405d1e00b8b340f50a8614210d8a4a13546428069ae00ff58ca220e67441742282e5a90e335a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3000 : ℕ := Short.expand stream stride rawCell3305
def rawCell3306 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 119)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3001 : ℕ := Short.expand stream stride rawCell3306
def rawCell3307 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 739)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3002 : ℕ := Short.expand stream stride rawCell3307
def rawCell3308 : ℕ := by
  run_tac
    let w := short (thin 10 0x10fc01814caea600320312cd7cd0d4d4a1a251d6b33886a6d1008f76a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3003 : ℕ := Short.expand stream stride rawCell3308
def rawCell3309 : ℕ := by
  run_tac
    let w := short (thin 10 0x10e40180fcae0149734c004d5b90d0d1eba9a942a381aea67100cda201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3004 : ℕ := Short.expand stream stride rawCell3309
def rawCell3310 : ℕ := by
  run_tac
    let w := short (thin 28 0x2ad010b060150d80e21c80943f0250340566cc05041caf03397003f2b40a65d0154a7a5f00b4d00080525b53000d01895a29fae15b90baf9a0f1a3d5335284c94759ca221b67442742285070352cce201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3005 : ℕ := Short.expand stream stride rawCell3310
def rawCell3311 : ℕ := by
  run_tac
    let w := short (thin 40 0x35a020b060290d80c21c81743f014b8a01e068094bc01da9f00736604a5d004cbb81200f9714300368c00cd0e80208397c0672bc07e5b014cb002a9474be0369a00c00a4a8a6001a0312f453f534a7a0398d40cadc8497cd0bc5c20954243716e80a6a501128eab944402ce880e845058e06a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3006 : ℕ := Short.expand stream stride rawCell3311
def rawCell3312 : ℕ := by
  run_tac
    let w := short (thin 10 0x10d801819caea5f0334d004e9ed0d0206ba039d6b2888699d100d08a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3007 : ℕ := Short.expand stream stride rawCell3312
def rawCell3313 : ℕ := by
  run_tac
    let w := short (thin 35 0x55a008fec0e2c18044360368720590fc06ae281581a0152f002a6cc0a807cb8a3000b43a00820e59819ca901f9700532c40aa5a52f802a6801802929a9800580c4ab14fd4f4f68622e10daa12138b7428081ae00e7588d1eae9a94164a3aae5110e33a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3008 : ℕ := Short.expand stream stride rawCell3313
def rawCell3314 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 721)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3009 : ℕ := Short.expand stream stride rawCell3314
def rawCell3315 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 717)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3010 : ℕ := Short.expand stream stride rawCell3315
def rawCell3316 : ℕ := by
  run_tac
    let w := short (thin 10 0x160c01841cae01f9720532ce9f90d176eba305d6a347aea6a500928ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3011 : ℕ := Short.expand stream stride rawCell3316
def rawCell3317 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 713)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3012 : ℕ := Short.expand stream stride rawCell3317
def rawCell3318 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 607)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3013 : ℕ := Short.expand stream stride rawCell3318
def rawCell3319 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 471)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3014 : ℕ := Short.expand stream stride rawCell3319
def rawCell3320 : ℕ := by
  run_tac
    let w := short (thin 10 0x13e401d0c80eaa90320b72ceaf10d2f121a8f942a121ae826f5098dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3015 : ℕ := Short.expand stream stride rawCell3320
def rawCell3321 : ℕ := by
  run_tac
    let w := short (thin 10 0xf1801c8f00eaa403355204d6650d2c1a1a5e242a0d5ae82435084dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3016 : ℕ := Short.expand stream stride rawCell3321
def rawCell3322 : ℕ := by
  run_tac
    let w := short (thin 10 0xed401c7b80eab003354804d6350d2cd21a58342a125ae81ab508486a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3017 : ℕ := Short.expand stream stride rawCell3322
def rawCell3323 : ℕ := by
  run_tac
    let w := short (thin 10 0x13c801d0b00e04d97356004e4010d467a1a59a42a625ae824b508356a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3018 : ℕ := Short.expand stream stride rawCell3323
def rawCell3324 : ℕ := by
  run_tac
    let w := short (thin 28 0x24b01058c014bd00e2790093b5024f0c055f80054f780f8ad03142c0363dc0d50b807a2200b2120081365b55800daa401b12e8624010bac6a0f8cf412b3484d60d09c77a1b59d426f58850c4b528496a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3019 : ℕ := Short.expand stream stride rawCell3324
def rawCell3325 : ℕ := by
  run_tac
    let w := short (thin 40 0x24002058c028bd00c2790173b5014abe01de180949981d7e9006fc004a49c04c278129e303151603413e5cd4b8029ef03d15a03e8580b47b810a170074440364240c026ca8ab001b54807625d0346ea0357b40d2008496350b9876a905ed76093a89669012c1a0b8ef402b3a80deb1059896a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3020 : ℕ := Short.expand stream stride rawCell3325
def rawCell3326 : ℕ := by
  run_tac
    let w := short (thin 10 0xc1001c6200e90f03344004e3250d090a1a54e42af58869ebd00c91a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3021 : ℕ := Short.expand stream stride rawCell3326
def rawCell3327 : ℕ := by
  run_tac
    let w := short (thin 10 0x8dc01bd180e90903321e04d6c50d0c1a1a12142ab3a869eb100bd7a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3022 : ℕ := Short.expand stream stride rawCell3327
def rawCell3328 : ℕ := by
  run_tac
    let w := short (thin 10 0xbd001c5680ea2203321204e2a50d27321a18342b1de86967500bd6201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3023 : ℕ := Short.expand stream stride rawCell3328
def rawCell3329 : ℕ := by
  run_tac
    let w := short (thin 28 0x1280103fe014b300e17a009237024c24055f600545e00f8e703115a035e8c0d517807a1700b23e00a8880b48480d90f01aa048622a50bad8a0f4e641230684c48509c7421b5c1426ba48523bd02acea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3024 : ℕ := Short.expand stream stride rawCell3329
def rawCell3330 : ℕ := by
  run_tac
    let w := short (thin 40 0x1830203fe028b300c17a01723701482201d848093ef01d663006fb0049f8004b658128b70313ee036a2c0cc818028bc03d1ce03e2b40b3d1810a2f00742e03647c0c51100890901b21e07540903282a030f740d1528496c50bc8020958d436b3280860d01090a0b8e8402b8280d74905c77a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3025 : ℕ := Short.expand stream stride rawCell3330
def rawCell3331 : ℕ := by
  run_tac
    let w := short (thin 10 0xc3801c6f00e91f03344804e4590d0ad21a53042ab8286974900c95a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3026 : ℕ := Short.expand stream stride rawCell3331
def rawCell3332 : ℕ := by
  run_tac
    let w := short (thin 10 0xb3001c7380ea1703323e04e3b10d29121a15a42b1d086970500ae9201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3027 : ℕ := Short.expand stream stride rawCell3332
def rawCell3333 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d00105960150480e16600930e024c0805657c0551380fa1c0311ce0363780d0094a7a2f00b45a00a85c0b48f80da2401b0928623b10bc8b20f5224122b484d4c109c7da1b6504272208523a102ae0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3028 : ℕ := Short.expand stream stride rawCell3333
def rawCell3334 : ℕ := by
  run_tac
    let w := short (thin 40 0x2510205960290480c16601730e01483e01d8100949a01d8020072be049f6004c10012a0e0300132b67dc0cd06802a2703d43803e39c0b46f01001294745e0368b40c50b80891f01b4480761250325720351540d1d884a4590bc54a095b14371928085690129820b8fb402ca080e44105c74201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3029 : ℕ := Short.expand stream stride rawCell3334
def rawCell3335 : ℕ := by
  run_tac
    let w := short (thin 10 0x104801d0e00ea2f03345a04c7df5d2a2a1a61742b1f686994100c88201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3030 : ℕ := Short.expand stream stride rawCell3335
def rawCell3336 : ℕ := by
  run_tac
    let w := short (thin 35 0x3a00090100e165804412036598058c3806a0f81560401526802a57c0ad070189f700b41a00a89c09d0e0098e70311bc04404a5a517802a2d01942e01a47c05d1200b84940e3efae22a50dad8a138c9428a8a86185d08a9120e15a416a6082e3ed0e328201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3031 : ℕ := Short.expand stream stride rawCell3336
def rawCell3337 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3032 : ℕ := Short.expand stream stride rawCell3337
def rawCell3338 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 461)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3033 : ℕ := Short.expand stream stride rawCell3338
def rawCell3339 : ℕ := by
  run_tac
    let w := short (thin 10 0xc0801cf900e91e03343204d2f50d2c4a1a8e442ab0686978900c7ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3034 : ℕ := Short.expand stream stride rawCell3339
def rawCell3340 : ℕ := by
  run_tac
    let w := short (thin 10 0x85001c7180e8f703323c04c3dd0d2d2a1a58942ab3486960d00af1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3035 : ℕ := Short.expand stream stride rawCell3340
def rawCell3341 : ℕ := by
  run_tac
    let w := short (thin 10 0xb1801cf780ea160331ee04d4150d45f21a5a542b19e86966900ac1a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3036 : ℕ := Short.expand stream stride rawCell3341
def rawCell3342 : ℕ := by
  run_tac
    let w := short (thin 28 0x11b0105540147fc0e163009214024c0a05598c0551800f8bc0313de03638c0d4738078ad00af4600a8580b47b80d91e01b0a68614150b87ba0f8be412b4a84d62509a7321b18342624285233d02acd201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3037 : ℕ := Short.expand stream stride rawCell3342
def rawCell3343 : ℕ := by
  run_tac
    let w := short (thin 40 0x17a0205540287fc0c16301721401483c01d814093dd01d7c4006cc6049fa404b558129f403116e03678c0cc74002a3003d17803e7bc0b4718108e700715a035e8c0c50b0088f701b23c07614d03447a0358440ca0a8483dd0bc6ea0957b436ad0809695012c4a0b4e640230680c48505c67a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3038 : ℕ := Short.expand stream stride rawCell3343
def rawCell3344 : ℕ := by
  run_tac
    let w := short (thin 10 0x86801c7a80e7a303318804d4550d0a4a1a54642a30686848500aa7201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3039 : ℕ := Short.expand stream stride rawCell3344
def rawCell3345 : ℕ := by
  run_tac
    let w := short (thin 10 0x7fc01c5e00e8ad032f4604d2b90d28421a14942a9cc86860d00890a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3040 : ℕ := Short.expand stream stride rawCell3345
def rawCell3346 : ℕ := by
  run_tac
    let w := short (thin 28 0x12501059c014b2c0e0ff80921a0249300560080550c00fa270311780363d40d50e0078e700b1bc00a2b40b3d180d8c401b09c8612b90ba8aa0f50841229284d51909a9121b15a426a60851399028c1a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3041 : ℕ := Short.expand stream stride rawCell3346
def rawCell3347 : ℕ := by
  run_tac
    let w := short (thin 40 0x18f02059c028b2c0c0ff81721a0145c201d260093ed81d7f700700404998c04b560129eb03141c0362dc0cc5e802a1803d44e03e2f00b47a810a1c0071ce0363780c4568087a301b1880761390327920353240c95c8494550ba82a090f743697a808525012a320b5224022b480d4c105a73201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3042 : ℕ := Short.expand stream stride rawCell3347
def rawCell3348 : ℕ := by
  run_tac
    let w := short (thin 10 0xb2c01d1380e8e70331bc04e4a50d2a921a5ea42aa4486856900a98201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3043 : ℕ := Short.expand stream stride rawCell3348
def rawCell3349 : ℕ := by
  run_tac
    let w := short (thin 35 0x24a008ae80e1670042cb0363fe05886806970815498014fb602a0080acf58188b700b17a00a86009d138098bc0311ea0468700a4738028de01915a019e8c05c6200b84e40f2528614150d87ba134bd428aa48617a908a8420e149416a8c82d4890e0ad201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3044 : ℕ := Short.expand stream stride rawCell3349
def rawCell3350 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 441)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3045 : ℕ := Short.expand stream stride rawCell3350
def rawCell3351 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3046 : ℕ := Short.expand stream stride rawCell3351
def rawCell3352 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 339)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3047 : ℕ := Short.expand stream stride rawCell3352
def rawCell3353 : ℕ := by
  run_tac
    let w := short (thin 10 0xba801d0e80e8e30333e404d4c90d2a121a8b742ab4a86962500c72201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3048 : ℕ := Short.expand stream stride rawCell3353
def rawCell3354 : ℕ := by
  run_tac
    let w := short (thin 10 0xaa801d1800e9ef0331c604d3c90d45c21a54242b17c86969500ac4a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3049 : ℕ := Short.expand stream stride rawCell3354
def rawCell3355 : ℕ := by
  run_tac
    let w := short (thin 28 0x1c40107f6014b380e1550092ea024c2a055fdc05007cafa180314600368740d5138078bc00b1ea00a7bc0b47180d9f201a1e7ae13c90ba9920f8b8412a8484e2dd09a8421b149426a8c8522f902ad2a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3050 : ℕ := Short.expand stream stride rawCell3355
def rawCell3356 : ℕ := by
  run_tac
    let w := short (thin 40 0x2480207f6028b380c1550172ea01481a01d8540948701d978006fee049f1004c05812ac70313d60367d00ccfb00200f97d43003e8c00b50e810a270071780363d40c4f78088e301b3e40743cf534282038aa40c9e48494c90bc47a095844370ea8095090145ba0b50840229280d51905c5f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3051 : ℕ := Short.expand stream stride rawCell3356
def rawCell3357 : ℕ := by
  run_tac
    let w := short (thin 10 0xb3801d0c00e8bc0331ea04e2d10d2b721a5f342aa1086852500aa3201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3052 : ℕ := Short.expand stream stride rawCell3357
def rawCell3358 : ℕ := by
  run_tac
    let w := short (thin 35 0x388008fb80e1fd8042ce036554058ba806a0681561501521c029fdc0ad638189f400b3ec00803e59d0c009a3003143a04689c0a45e0028f50193de01a38c05cf900b0f3d4f16886223d0dac2213875428adc8617cd08c5c20e54241716e82d4210e0a4a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3053 : ℕ := Short.expand stream stride rawCell3358
def rawCell3359 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 329)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3054 : ℕ := Short.expand stream stride rawCell3359
def rawCell3360 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 330)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3055 : ℕ := Short.expand stream stride rawCell3360
def rawCell3361 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 302)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3056 : ℕ := Short.expand stream stride rawCell3361
def rawCell3362 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 304)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3057 : ℕ := Short.expand stream stride rawCell3362
def rawCell3363 : ℕ := by
  run_tac
    let w := short (thin 10 0xfec01807caea3003343a04e2cd0d4a7a1a98d42b17086950900c5ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3058 : ℕ := Short.expand stream stride rawCell3363
def rawCell3364 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 305)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3059 : ℕ := Short.expand stream stride rawCell3364
def rawCell3365 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 306)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3060 : ℕ := Short.expand stream stride rawCell3365
def rawCell3366 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 307)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3061 : ℕ := Short.expand stream stride rawCell3366
def rawCell3367 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3062 : ℕ := Short.expand stream stride rawCell3367
def rawCell3368 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 309)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3063 : ℕ := Short.expand stream stride rawCell3368
def rawCell3369 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 598)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3064 : ℕ := Short.expand stream stride rawCell3369
def rawCell3370 : ℕ := by
  run_tac
    let w := short (thin 10 0xe8401c7400ea9703354604d62d0d2bda1a56842a0bdae8127508426a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3065 : ℕ := Short.expand stream stride rawCell3370
def rawCell3371 : ℕ := by
  run_tac
    let w := short (thin 10 0x12fc01cf180e04f97352e04e3410d46ea1a57b42a61dae817b50824ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3066 : ℕ := Short.expand stream stride rawCell3371
def rawCell3372 : ℕ := by
  run_tac
    let w := short (thin 28 0x23f010562014b540e25f8093a1024ea2055f78054fa00f8b70313c60363a00d4fb807a8b00b20600813e5b54b80daa301b3408623410bac5a0f8dd412af684d5a109c8021b58d426b32850c3b5282f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3067 : ℕ := Short.expand stream stride rawCell3372
def rawCell3373 : ℕ := by
  run_tac
    let w := short (thin 10 0xc2c01c5e80e90303341804e32d0d07ba1a4bd42ab1a86966500d5e201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3068 : ℕ := Short.expand stream stride rawCell3373
def rawCell3374 : ℕ := by
  run_tac
    let w := short (thin 10 0xb5401c5b80ea8b03320604e2490d282a1a0f742b20086963500acca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3069 : ℕ := Short.expand stream stride rawCell3374
def rawCell3375 : ℕ := by
  run_tac
    let w := short (thin 40 0x2570205740290100c16a81730b01483001d7b4094ad01d7db007268049f7804bf70129db03000d2b68680cd410029eb03d41c03e2dc0b45e8100099473ee0368340c54580890301b4180761fd0328120350940d12484a32d0bc6820958b43712c8083dd0125ea0b8a9402b6280e32505c80201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3070 : ℕ := Short.expand stream stride rawCell3375
def rawCell3376 : ℕ := by
  run_tac
    let w := short (thin 10 0x101001d0700e9f703341a04c72f5d25721a51542b1528696c500c64a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3071 : ℕ := Short.expand stream stride rawCell3376
def rawCell3377 : ℕ := by
  run_tac
    let w := short (thin 35 0x3a600903c0e15d0044040365aa058c2c06a0c0155ed0152b402a4d00aced818a1a00b50400a7ac09d070098b703117a0440265a4fb802a0d01951601a40c05d0600b87f40e397ae23410dac5a1389642895c86145508a82a0e0f741697a82e2a50e2d8a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3072 : ℕ := Short.expand stream stride rawCell3377
def rawCell3378 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 285)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3073 : ℕ := Short.expand stream stride rawCell3378
def rawCell3379 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 279)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3074 : ℕ := Short.expand stream stride rawCell3379
def rawCell3380 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 281)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3075 : ℕ := Short.expand stream stride rawCell3380
def rawCell3381 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 695)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3076 : ℕ := Short.expand stream stride rawCell3381
def rawCell3382 : ℕ := by
  run_tac
    let w := short (thin 10 0xb8001cfb00e8e803341604d4250d2c221a87542aaf68695a100c67201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3077 : ℕ := Short.expand stream stride rawCell3382
def rawCell3383 : ℕ := by
  run_tac
    let w := short (thin 10 0xac401cfa00e9e30331d004d4090d447a1a58442b1ba8695ed00ab4201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3078 : ℕ := Short.expand stream stride rawCell3383
def rawCell3384 : ℕ := by
  run_tac
    let w := short (thin 40 0x23c0207dc028ae80c1588172e00147fa01d80c0948b01d90e006fb6049ee804bf5812abf0313b60368100ccfa802ac703d3d603e7d00b4fb010a0e00716e0362f40c4f18088e801b4160743e753429a0388a40ca048494250bc4ba095804371a28096110143aa0b5054021ee80d2f505c6ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3079 : ℕ := Short.expand stream stride rawCell3384
def rawCell3385 : ℕ := by
  run_tac
    let w := short (thin 10 0xae801cf580e8b703317a04e1250d27921a53242aa0a8683dd00a5ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3080 : ℕ := Short.expand stream stride rawCell3385
def rawCell3386 : ℕ := by
  run_tac
    let w := short (thin 35 0x380008fc80e1f70042ba036562058b80069fe81560301522c029f6c0ad5f818a0400b3ea00ab1c09cf58099f40313ec0468380a45b8028bd0193c601a3a005d0580b0f9d4f09286225d0dac02138d14289e48614c908c47a0e5844170ea82d4150e07ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3081 : ℕ := Short.expand stream stride rawCell3386
def rawCell3387 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 251)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3082 : ℕ := Short.expand stream stride rawCell3387
def rawCell3388 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 246)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3083 : ℕ := Short.expand stream stride rawCell3388
def rawCell3389 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 242)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3084 : ℕ := Short.expand stream stride rawCell3389
def rawCell3390 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 611)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3085 : ℕ := Short.expand stream stride rawCell3390
def rawCell3391 : ℕ := by
  run_tac
    let w := short (thin 10 0xfb801d6380e9f40333ec04e1390d42821a8aa42b11e86961100c3aa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3086 : ℕ := Short.expand stream stride rawCell3391
def rawCell3392 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 235)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3087 : ℕ := Short.expand stream stride rawCell3392
def rawCell3393 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 231)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3088 : ℕ := Short.expand stream stride rawCell3393
def rawCell3394 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3089 : ℕ := Short.expand stream stride rawCell3394
def rawCell3395 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 211)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3090 : ℕ := Short.expand stream stride rawCell3395
def rawCell3396 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 321)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3091 : ℕ := Short.expand stream stride rawCell3396
def rawCell3397 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 206)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3092 : ℕ := Short.expand stream stride rawCell3397
def rawCell3398 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 596)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3093 : ℕ := Short.expand stream stride rawCell3398
def rawCell3399 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 336)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3094 : ℕ := Short.expand stream stride rawCell3399
def rawCell3400 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 338)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3095 : ℕ := Short.expand stream stride rawCell3400
def rawCell3401 : ℕ := by
  run_tac
    let w := short (thin 10 0x144401cfa80eabb0320bf2ce9c90d2c021a8d142a131ae81e35098c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3096 : ℕ := Short.expand stream stride rawCell3401
def rawCell3402 : ℕ := by
  run_tac
    let w := short (thin 10 0x13dc01d0200e06097357604e8d10d44ba1a58042a63fae82635083c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3097 : ℕ := Short.expand stream stride rawCell3402
def rawCell3403 : ℕ := by
  run_tac
    let w := short (thin 28 0x35e0107e401503c0e27b8095110250060565680555f80f9db0314080367d40d0034a7a1a00b5040081825b55d80d05f95a7e7ae28d10bd3920f897412b0084e34509c6821b58b42712c850c7f5284c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3098 : ℕ := Short.expand stream stride rawCell3403
def rawCell3404 : ℕ := by
  run_tac
    let w := short (thin 40 0x3770207e402903c0c27b817511014d1001e00c09048cbd9160072b404a65804cb401201c9700ab2b428a5c84c4a2abf03d3b603e8100b4fa810006947434036a080c0304a8abb01a0bf2f4fcf534d0203a2540d46884a9c90b9ddea920fd766e1a8960101468a0b8d0402b1680e2590598fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3099 : ℕ := Short.expand stream stride rawCell3404
def rawCell3405 : ℕ := by
  run_tac
    let w := short (thin 10 0x103c01ced80ea1a03350404c9175d28121a50942b1a086962d00c4b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3100 : ℕ := Short.expand stream stride rawCell3405
def rawCell3406 : ℕ := by
  run_tac
    let w := short (thin 35 0x6bc009e740e1f900440f0369ee05944406b440158030141232aa5680a80e4b80a294a13128aafc09ced809a040313ea04401a5a50d002a820180c129aaec0582fcab3f3d4e48bae0eef5d907eb3370d68a0486142508c4ba0e5804171a282e3410e2c5a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3101 : ℕ := Short.expand stream stride rawCell3406
def rawCell3407 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 218)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3102 : ℕ := Short.expand stream stride rawCell3407
def rawCell3408 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 219)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3103 : ℕ := Short.expand stream stride rawCell3408
def rawCell3409 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 220)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3104 : ℕ := Short.expand stream stride rawCell3409
def rawCell3410 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 609)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3105 : ℕ := Short.expand stream stride rawCell3410
def rawCell3411 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 222)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3106 : ℕ := Short.expand stream stride rawCell3411
def wireM22R28S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [90, 108, 119, 739, 721, 717, 713, 607, 471, 466, 461, 441]
    let y ← collect [3277, 3295, 3306, 3307, 3314, 3315, 3317, 3318, 3319, 3337, 3338, 3350]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM22R28S0 : Bundle.Follows s 35184372088832 wireM22R28S0.1 wireM22R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM22R28S1 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [421, 339, 329, 330, 302, 304, 305, 306, 307, 600, 309, 598]
    let y ← collect [3351, 3352, 3359, 3360, 3361, 3362, 3364, 3365, 3366, 3367, 3368, 3369]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM22R28S1 : Bundle.Follows s 35184372088832 wireM22R28S1.1 wireM22R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM22R28S2 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [285, 279, 281, 695, 251, 246, 242, 611, 235, 231, 210, 211]
    let y ← collect [3378, 3379, 3380, 3381, 3387, 3388, 3389, 3390, 3392, 3393, 3394, 3395]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM22R28S2 : Bundle.Follows s 35184372088832 wireM22R28S2.1 wireM22R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM22R28S3 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [321, 206, 596, 336, 338, 218, 219, 220, 609, 222]
    let y ← collect [3396, 3397, 3398, 3399, 3400, 3407, 3408, 3409, 3410, 3411]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM22R28S3 : Bundle.Follows s 35184372088832 wireM22R28S3.1 wireM22R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q2963 : Good s t2963 := shift hs t2963 35184372090882 0x4500074e50003000a5b0057d7000e000a5d00583a0019000aea00585e00130029720031a5001a002680003202001a0029d50032040015002a5a003333001a002a110032ea0001002cea0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2964 : Good s t2964 := shift hs t2964 35184372090944 0x4430074e50003000a330057d7000e000ae700583a0019000a7000585e001300295d0031a5001a0029a8003202001a0026910032040015002ce4003333001a002a2c0032ea0001002a5a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2965 : Good s t2965 := shift hs t2965 35184372090912 0x1fc0074e500080003200057d7000500044e0057fa001c00044300583a000900036400585e001200081600323f00150009a7003192000a000a5c003290000f000a580031f40018000a33003202000d000953003204001a000af90032a90007000b0300321e0005000a780032480002000ae70033330016000a700032ea000d000a5d0033b6000d0025100016ab001800295d0012d800170026b200130d000f0029a80017b800090026910013d100130026800017f60013002d360017f4001b002a7e0013bb0013002a8d0018260014002ce400235e0005002a2c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2966 : Good s t2966 := shift hs t2966 35184372090912 0x25500587b00100003200057d7000a00044e0057fa001800044300583a001700036400585e000a0005b200349f000700081600323f00120007d80031ac001d00083f0031a800030009a7003192001200098a0031cd00090008870031ba00120008e70031a60018000a2f0031a5000d000a170031db001900091f0031f90002000a5c003290001e000a580031f4000f000a3300320200160009530032040010000af90032a90003000b0300321e000d000a780032480018000ae70033330008000a700032ea000d000a5d0033b6001d0025100016ab000600258400127c00030021bc0012fc000600295d0012d800120026b200130d001700294a001a5b00090026230015e2001b002634001a8900020026910013d100020026800017f6000b002d360017f40001002a7e0013bb0003002a8d001826000b002ce400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2967 : Good s t2967 := shift hs t2967 35184372091936 0x44e0074e50003000a580057d7000e000b0300583a0019000a7800585e00130029c80031a5001a0029dc003202001a0027040032040015002d36003333001a002a7e0032ea0001002a8d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2968 : Good s t2968 := shift hs t2968 35184372091904 0x2b50074e500080004380057d700050005740057fa001c00044e00583a000900046c00585e001200084400323f0015000a93003192000a000b01003290000f000b000031f40018000a58003202000d000a69003204001a000b530032a90007000af900321e0005000af80032480002000b030033330016000a780032ea000d000aec0033b6000d00298b0016ab00180029c80012d80017002a1e00130d000f0029dc0017b800090027040013d10013002a230017f60013002db30017f4001b002afa0013bb0013002d690018260014002d3600235e0005002a7e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2969 : Good s t2969 := shift hs t2969 35184372091904 0x37a00587b00100004380057d7000a0005740057fa001800044e00583a001700046c00585e000a0005fc00349f000700084400323f001200095f0031ac001d0009940031a80003000a9300319200120009a70031cd00090009d30031ba0012000a1c0031a60018000ade0031a5000d000a2f0031db0019000a2d0031f90002000b01003290001e000b000031f4000f000a580032020016000a690032040010000b530032a90003000af900321e000d000af80032480018000b030033330008000a780032ea000d000aec0033b6001d00298b0016ab00060025a700127c00030026790012fc00060029c80012d80012002a1e00130d001700295d001a5b00090026b20015e2001b002972001a8900020027040013d10002002a230017f6000b002db30017f40001002afa0013bb0003002d69001826000b002d3600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2970 : Good s t2970 := shift hs t2970 35184372092928 0x5740074e50003000b000057d7000e000af900583a0019000af800585e0013002dfe0031a5001a002b4d003202001a002b3b0032040015002db3003333001a002afa0032ea0001002d690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2971 : Good s t2971 := shift hs t2971 35184372091904 0x2b50074e500020004120057e4001c0004380057d700040005740057fa001b00044e00583a001600046c00585e000d0005fc00349f001500084400323f000a00095f0031ac000a000a930031920015000a1c0031a60018000a2f0031db0005000a2d0031f90002000b010032900013000b000031f40009000a580032020018000a690032040011000b530032a90014000af900321e0002000af8003248000c000b030033330006000a780032ea000b000aec0033b6000b00298b0016ab0007002dfe0016fc001800295d001a5b001b0026b20015e20013002972001a890014002b4d00139a0018002b3b00139700110029dc0017b8000e0027040013d1000b002a230017f6000b002db30017f4001c002afa0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2972 : Good s t2972 := Bundle.recover ready fiveMask_ok wiredM22R28S0 0 (by decide) t2972 q71 (by decide +kernel) (by decide +kernel)
lemma q2973 : Good s t2973 := shift hs t2973 35184372121603 0x4490074e50003000ae50057d7000e000a5300583a0019000adc00585e00130025b00031a5001a002a64003202001a002cde0032040015002a2b003333001a002a2a0032ea0001002cfd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2974 : Good s t2974 := shift hs t2974 35184372121634 0x3430074e50003000a470057d7000e000a4f00583a0019000a5300585e00130021830031a5001a002a24003202001a002a640032040015002a6d003333001a002a2b0032ea0001002a2a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2975 : Good s t2975 := shift hs t2975 35184372121665 0x32a0074e50003000a490057d7000e000a4b00583a0019000a4f00585e00130021e50031a5001a002a3f003202001a002a240032040015002a59003333001a002a6d0032ea0001002a2b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2976 : Good s t2976 := shift hs t2976 35184372121696 0x4400074e50003000ad90057d7000e000ae600583a0019000a4b00585e00130025480031a5001a002cfe003202001a002a3f0032040015002d15003333001a002a590032ea0001002a6d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2977 : Good s t2977 := shift hs t2977 35184372121664 0x1ed0074e5000800040a0057d700050003130057fa001c00044000583a000900032a00585e00120007a500323f0015000818003192000a000ae0003290000f000a360031f40018000ad9003202000d000a49003204001a000a330032a90007000a3a00321e000500092c0032480002000ae60033330016000a4b0032ea000d000a4f0033b6000d0028f10016ab00180025480012d800170021e500130d000f002cfe0017b80009002a3f0013d10013002a240017f600130029bd0017f4001b0026a30013bb00130026890018260014002d1500235e0005002a59001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2978 : Good s t2978 := shift hs t2978 35184372121664 0x25600587b001000040a0057d7000a0003130057fa001800044000583a001700032a00585e000a00056800349f00070007a500323f00120007e90031ac001d0009420031a8000300081800319200120009510031cd00090008360031ba00120009ef0031a600180008ad0031a5000d000a160031db00190008f70031f90002000ae0003290001e000a360031f4000f000ad90032020016000a490032040010000a330032a90003000a3a00321e000d00092c0032480018000ae60033330008000a4b0032ea000d000a4f0033b6001d0028f10016ab000600292000127c00030026070012fc00060025480012d800120021e500130d0017002931001a5b00090025fc0015e2001b0025e5001a890002002a3f0013d10002002a240017f6000b0029bd0017f400010026a30013bb0003002689001826000b002d1500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2979 : Good s t2979 := shift hs t2979 35184372122626 0x3280074e50003000a3c0057d7000e00092b00583a0019000a4100585e00130025920031a5001a0026a7003202001a0029e70032040015002689003333001a0026c30032ea00010029c60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2980 : Good s t2980 := shift hs t2980 35184372122657 0x2450074e5000300093d0057d7000e00092c00583a001900092b00585e00130021bc0031a5001a002699003202001a0026a700320400150026a3003333001a0026890032ea00010026c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2981 : Good s t2981 := shift hs t2981 35184372122688 0x3130074e50003000a360057d7000e000a3a00583a001900092c00585e00130025840031a5001a00299f003202001a00269900320400150029bd003333001a0026a30032ea00010026890033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2982 : Good s t2982 := shift hs t2982 35184372122656 0x14b0074e500080003010057d700050003200057fa001c00031300583a000900024500585e001200063b00323f001500083f003192000a000a5f003290000f000a5c0031f40018000a36003202000d00093d003204001a000a580032a90007000a3300321e00050009530032480002000a3a003333001600092c0032ea000d00092b0033b6000d0025540016ab00180025840012d800170021bc00130d000f00299f0017b800090026990013d100130026a70017f600130029a80017f4001b0026910013bb001300268000182600140029bd00235e00050026a3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2983 : Good s t2983 := shift hs t2983 35184372122656 0x18e00587b00100003010057d7000a0003200057fa001800031300583a001700024500585e000a00042700349f000700063b00323f00120006630031ac001d00082f0031a8000300083f00319200120008180031cd00090006da0031ba00120008bc0031a600180008e70031a5000d0008ad0031db00190007a30031f90002000a5f003290001e000a5c0031f4000f000a36003202001600093d0032040010000a580032a90003000a3300321e000d0009530032480018000a3a003333000800092c0032ea000d00092b0033b6001d0025540016ab000600256a00127c00030021ab0012fc00060025840012d800120021bc00130d0017002548001a5b00090021e50015e2001b002183001a8900020026990013d100020026a70017f6000b0029a80017f400010026910013bb0003002680001826000b0029bd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2984 : Good s t2984 := shift hs t2984 35184372123649 0x33f0074e50003000a650057d7000e00095300583a0019000a5b00585e00130026790031a5001a0026cd003202001a002a500032040015002691003333001a0026800032ea00010029d50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2985 : Good s t2985 := shift hs t2985 35184372123680 0x3200074e50003000a5c0057d7000e000a3300583a001900095300585e00130025a70031a5001a0029cc003202001a0026cd00320400150029a8003333001a0026910032ea00010026800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2986 : Good s t2986 := shift hs t2986 35184372123648 0x1e10074e500080004330057d700050004380057fa001c00032000583a000900033f00585e00120006a700323f0015000994003192000a000af6003290000f000b010031f40018000a5c003202000d000a65003204001a000b000032a90007000a5800321e0005000a690032480002000a3300333300160009530032ea000d000a5b0033b6000d0029160016ab00180025a70012d8001700267900130d000f0029cc0017b800090026cd0013d10013002a500017f600130029dc0017f4001b0027040013bb0013002a2300182600140029a800235e0005002691001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2987 : Good s t2987 := shift hs t2987 35184372123648 0x27100587b00100004330057d7000a0004380057fa001800032000583a001700033f00585e000a00049900349f00070006a700323f00120008020031ac001d00098f0031a80003000994003192001200083f0031cd000900084b0031ba0012000a270031a60018000a1c0031a5000d0008e70031db00190008de0031f90002000af6003290001e000b010031f4000f000a5c0032020016000a650032040010000b000032a90003000a5800321e000d000a690032480018000a3300333300080009530032ea000d000a5b0033b6001d0029160016ab00060025b400127c000300264c0012fc00060025a70012d8001200267900130d0017002584001a5b00090021bc0015e2001b002592001a8900020026cd0013d10002002a500017f6000b0029dc0017f400010027040013bb0003002a23001826000b0029a800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2988 : Good s t2988 := shift hs t2988 35184372124672 0x4380074e50003000b010057d7000e000a5800583a0019000a6900585e0013002ae60031a5001a002b30003202001a002b5800320400150029dc003333001a0027040032ea0001002a230033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2989 : Good s t2989 := shift hs t2989 35184372123648 0x1e10074e500020002cb0057e4001c0004330057d700040004380057fa001b00032000583a001600033f00585e000d00049900349f00150006a700323f000a0008020031ac000a0009940031920015000a270031a600180008e70031db00050008de0031f90002000af60032900013000b010031f40009000a5c0032020018000a650032040011000b000032a90014000a5800321e0002000a69003248000c000a3300333300060009530032ea000b000a5b0033b6000b0029160016ab0007002ae60016fc0018002584001a5b001b0021bc0015e20013002592001a890014002b3000139a0018002b5800139700110029cc0017b8000e0026cd0013d1000b002a500017f6000b0029dc0017f4001c0027040013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2990 : Good s t2990 := Bundle.recover ready fiveMask_ok wiredM22R28S0 5 (by decide) t2990 q89 (by decide +kernel) (by decide +kernel)
lemma q2991 : Good s t2991 := shift hs t2991 35184372154370 0x44b0074e50003000ae40057d7000e000a4700583a0019000ae500585e00130025a80031a5001a002a16003202001a002d1c0032040015002a24003333001a002a640032ea0001002cde0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2992 : Good s t2992 := shift hs t2992 35184372154401 0x32d0074e50003000a600057d7000e000a4900583a0019000a4700585e00130021ab0031a5001a0029fe003202001a002a160032040015002a3f003333001a002a240032ea0001002a640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2993 : Good s t2993 := shift hs t2993 35184372154432 0x40a0074e50003000ae00057d7000e000ad900583a0019000a4900585e001300256a0031a5001a002cee003202001a0029fe0032040015002cfe003333001a002a3f0032ea0001002a240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2994 : Good s t2994 := shift hs t2994 35184372154400 0x1d70074e500080004390057d700050003010057fa001c00040a00583a000900032d00585e00120007a700323f001500082f003192000a000aeb003290000f000a5f0031f40018000ae0003202000d000a60003204001a000a5c0032a90007000a3600321e000500093d0032480002000ad90033330016000a490032ea000d000a470033b6000d0028b20016ab001800256a0012d800170021ab00130d000f002cee0017b800090029fe0013d10013002a160017f6001300299f0017f4001b0026990013bb00130026a70018260014002cfe00235e0005002a3f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2995 : Good s t2995 := shift hs t2995 35184372155393 0x32f0074e50003000a680057d7000e00093d00583a0019000a3c00585e001300264c0031a5001a0026d6003202001a002a730032040015002699003333001a0026a70032ea00010029e70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2996 : Good s t2996 := shift hs t2996 35184372155424 0x3010074e50003000a5f0057d7000e000a3600583a001900093d00585e00130025b40031a5001a0029a6003202001a0026d6003204001500299f003333001a0026990032ea00010026a70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2997 : Good s t2997 := shift hs t2997 35184372155392 0x1c90074e500080004360057d700050004330057fa001c00030100583a000900032f00585e00120006a000323f001500098f003192000a000aff003290000f000af60031f40018000a5f003202000d000a68003204001a000b010032a90007000a5c00321e0005000a650032480002000a36003333001600093d0032ea000d000a3c0033b6000d0029150016ab00180025b40012d8001700264c00130d000f0029a60017b800090026d60013d10013002a730017f600130029cc0017f4001b0026cd0013bb0013002a50001826001400299f00235e0005002699001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2998 : Good s t2998 := shift hs t2998 35184372155392 0x25b00587b00100004360057d7000a0004330057fa001800030100583a001700032f00585e000a00047f00349f00070006a000323f00120007f70031ac001d0009b30031a8000300098f003192001200082f0031cd000900084e0031ba0012000a180031a60018000a270031a5000d0008bc0031db00190008f50031f90002000aff003290001e000af60031f4000f000a5f0032020016000a680032040010000b010032a90003000a5c00321e000d000a650032480018000a36003333000800093d0032ea000d000a3c0033b6001d0029150016ab00060025d000127c00030026550012fc00060025b40012d8001200264c00130d001700256a001a5b00090021ab0015e2001b0025a8001a8900020026d60013d10002002a730017f6000b0029cc0017f400010026cd0013bb0003002a50001826000b00299f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2999 : Good s t2999 := shift hs t2999 35184372156416 0x4330074e50003000af60057d7000e000a5c00583a0019000a6500585e0013002ae70031a5001a002b62003202001a002b6d00320400150029cc003333001a0026cd0032ea0001002a500033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3000 : Good s t3000 := shift hs t3000 35184372155392 0x1c90074e500020002ce0057e4001c0004360057d700040004330057fa001b00030100583a001600032f00585e000d00047f00349f00150006a000323f000a0007f70031ac000a00098f0031920015000a180031a600180008bc0031db00050008f50031f90002000aff0032900013000af60031f40009000a5f0032020018000a680032040011000b010032a90014000a5c00321e0002000a65003248000c000a36003333000600093d0032ea000b000a3c0033b6000b0029150016ab0007002ae70016fc001800256a001a5b001b0021ab0015e200130025a8001a890014002b6200139a0018002b6d00139700110029a60017b8000e0026d60013d1000b002a730017f6000b0029cc0017f4001c0026cd0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3001 : Good s t3001 := Bundle.recover ready fiveMask_ok wiredM22R28S0 10 (by decide) t3001 q100 (by decide +kernel) (by decide +kernel)
lemma q3002 : Good s t3002 := Bundle.recover ready fiveMask_ok wiredM22R28S0 15 (by decide) t3002 q630 (by decide +kernel) (by decide +kernel)
lemma q3003 : Good s t3003 := shift hs t3003 35184372187137 0x43f0074e50003000af50057d7000e000a6000583a0019000ae400585e00130026550031a5001a002a0b003202001a002d7f00320400150029fe003333001a002a160032ea0001002d1c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3004 : Good s t3004 := shift hs t3004 35184372187168 0x4390074e50003000aeb0057d7000e000ae000583a0019000a6000585e00130025d00031a5001a002cd1003202001a002a0b0032040015002cee003333001a0029fe0032ea0001002a160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3005 : Good s t3005 := shift hs t3005 35184372187136 0x2ad0074e500080005830057d700050004360057fa001c00043900583a000900043f00585e001200081a00323f00150009b3003192000a000b4f003290000f000aff0031f40018000aeb003202000d000af5003204001a000af60032a90007000a5f00321e0005000a680032480002000ae00033330016000a600032ea000d000ae40033b6000d002c7d0016ab00180025d00012d8001700265500130d000f002cd10017b80009002a0b0013d10013002d7f0017f600130029a60017f4001b0026d60013bb0013002a730018260014002cee00235e00050029fe001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3006 : Good s t3006 := shift hs t3006 35184372187136 0x35a00587b00100005830057d7000a0004360057fa001800043900583a001700043f00585e000a0005c500349f000700081a00323f00120009780031ac001d000a9f0031a800030009b300319200120009740031cd00090009770031ba0012000adb0031a60018000a180031a5000d000a300031db0019000a1d0031f90002000b4f003290001e000aff0031f4000f000aeb0032020016000af50032040010000af60032a90003000a5f00321e000d000a680032480018000ae00033330008000a600032ea000d000ae40033b6001d002c7d0016ab00060029b100127c00030029ef0012fc00060025d00012d8001200265500130d001700291a001a5b00090025a40015e2001b002919001a890002002a0b0013d10002002d7f0017f6000b0029a60017f400010026d60013bb0003002a73001826000b002cee00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3007 : Good s t3007 := shift hs t3007 35184372188160 0x4360074e50003000aff0057d7000e000a5f00583a0019000a6800585e0013002add0031a5001a002b6e003202001a002b6700320400150029a6003333001a0026d60032ea0001002a730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3008 : Good s t3008 := shift hs t3008 35184372187136 0x2ad0074e500020003fb0057e4001c0005830057d700040004360057fa001b00043900583a001600043f00585e000d0005c500349f001500081a00323f000a0009780031ac000a0009b30031920015000adb0031a60018000a300031db0005000a1d0031f90002000b4f0032900013000aff0031f40009000aeb0032020018000af50032040011000af60032a90014000a5f00321e0002000a68003248000c000ae00033330006000a600032ea000b000ae40033b6000b002c7d0016ab0007002add0016fc001800291a001a5b001b0025a40015e20013002919001a890014002b6e00139a0018002b670013970011002cd10017b8000e002a0b0013d1000b002d7f0017f6000b0029a60017f4001c0026d60013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3009 : Good s t3009 := Bundle.recover ready fiveMask_ok wiredM22R28S0 20 (by decide) t3009 q614 (by decide +kernel) (by decide +kernel)
lemma q3010 : Good s t3010 := Bundle.recover ready fiveMask_ok wiredM22R28S0 25 (by decide) t3010 q611 (by decide +kernel) (by decide +kernel)
lemma q3011 : Good s t3011 := shift hs t3011 35184372219904 0x5830074e50003000b4f0057d7000e000aeb00583a0019000af500585e0013002ae00031a5001a002e1b003202001a002e330032040015002cd1003333001a002a0b0032ea0001002d7f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3012 : Good s t3012 := Bundle.recover ready fiveMask_ok wiredM22R28S0 30 (by decide) t3012 q608 (by decide +kernel) (by decide +kernel)
lemma q3013 : Good s t3013 := Bundle.recover ready fiveMask_ok wiredM22R28S0 35 (by decide) t3013 q510 (by decide +kernel) (by decide +kernel)
lemma q3014 : Good s t3014 := Bundle.recover ready fiveMask_ok wiredM22R28S0 40 (by decide) t3014 q387 (by decide +kernel) (by decide +kernel)
lemma q3015 : Good s t3015 := shift hs t3015 35184373137411 0x4f90074e50003000a190057d7000e000aa900583a0019000b2700585e0013002b1e0031a5001a002644003202001a00295b0032040015002bbe003333001a002bc90032ea0001002e490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3016 : Good s t3016 := shift hs t3016 35184373137442 0x3c60074e5000300091e0057d7000e000aa400583a0019000aa900585e00130025fb0031a5001a0025e5003202001a0026440032040015002b98003333001a002bbe0032ea0001002bc90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3017 : Good s t3017 := shift hs t3017 35184373137473 0x3b50074e500030008f70057d7000e000ab000583a0019000aa400585e00130025ef0031a5001a0025fc003202001a0025e50032040015002bc0003333001a002b980032ea0001002bbe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3018 : Good s t3018 := shift hs t3018 35184373137504 0x4f20074e50003000a160057d7000e000b1900583a0019000ab000585e00130029620031a5001a002931003202001a0025fc0032040015002e40003333001a002bc00032ea0001002b980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3019 : Good s t3019 := shift hs t3019 35184373137472 0x24b0074e500080002c60057d700050002f40057fa001c0004f200583a00090003b500585e001200078600323f00150007e0003192000a0009ef003290000f0008ad0031f40018000a16003202000d0008f7003204001a000a170032a90007000a2200321e00050009090032480002000b190033330016000ab00032ea000d000aa40033b6000d0028f90016ab00180029620012d800170025ef00130d000f0029310017b800090025fc0013d100130025e50017f600130029510017f4001b0025ff0013bb001300280e0018260014002e4000235e0005002bc0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3020 : Good s t3020 := shift hs t3020 35184373137472 0x24000587b00100002c60057d7000a0002f40057fa00180004f200583a00170003b500585e000a00055f00349f000700078600323f00120009330031ac001d0007e90031a800030007e000319200120009270031cd000900084f0031ba00120009e30031a60018000a8b0031a5000d000b1b0031db0019000a970031f900020009ef003290001e0008ad0031f4000f000a1600320200160008f70032040010000a170032a90003000a2200321e000d0009090032480018000b190033330008000ab00032ea000d000aa40033b6001d0028f90016ab000600293f00127c00030025dd0012fc00060029620012d800120025ef00130d0017002e3c001a5b0009002b8c0015e2001b002b77001a8900020025fc0013d100020025e50017f6000b0029510017f400010025ff0013bb000300280e001826000b002e4000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3021 : Good s t3021 := shift hs t3021 35184373138434 0x3040074e500030008c40057d7000e00090f00583a0019000a2000585e001300292b0031a5001a002183003202001a0025b0003204001500280e003333001a0028110032ea00010029850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3022 : Good s t3022 := shift hs t3022 35184373138465 0x2370074e500030007a30057d7000e00090900583a001900090f00585e00130026130031a5001a0021e5003202001a00218300320400150025ff003333001a00280e0032ea00010028110033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells51 : List ℕ := [rawCell3264, rawCell3265, rawCell3266, rawCell3267, rawCell3268, rawCell3269, rawCell3270, rawCell3271, rawCell3272, rawCell3273, rawCell3274, rawCell3275, rawCell3276, rawCell3277, rawCell3278, rawCell3279, rawCell3280, rawCell3281, rawCell3282, rawCell3283, rawCell3284, rawCell3285, rawCell3286, rawCell3287, rawCell3288, rawCell3289, rawCell3290, rawCell3291, rawCell3292, rawCell3293, rawCell3294, rawCell3295, rawCell3296, rawCell3297, rawCell3298, rawCell3299, rawCell3300, rawCell3301, rawCell3302, rawCell3303, rawCell3304, rawCell3305, rawCell3306, rawCell3307, rawCell3308, rawCell3309, rawCell3310, rawCell3311, rawCell3312, rawCell3313, rawCell3314, rawCell3315, rawCell3316, rawCell3317, rawCell3318, rawCell3319, rawCell3320, rawCell3321, rawCell3322, rawCell3323, rawCell3324, rawCell3325, rawCell3326, rawCell3327]
def group51 : Short.Bucket s stream stride := ⟨cells51,by decide +kernel,directPush (x:=rawCell3264) (by decide +kernel) q2959 (directPush (x:=rawCell3265) (by decide +kernel) q2960 (directPush (x:=rawCell3266) (by decide +kernel) q2961 (directPush (x:=rawCell3267) (by decide +kernel) q2962 (directPush (x:=rawCell3268) (by decide +kernel) q2963 (directPush (x:=rawCell3269) (by decide +kernel) q2964 (directPush (x:=rawCell3270) (by decide +kernel) q2965 (directPush (x:=rawCell3271) (by decide +kernel) q2966 (directPush (x:=rawCell3272) (by decide +kernel) q2967 (directPush (x:=rawCell3273) (by decide +kernel) q2968 (directPush (x:=rawCell3274) (by decide +kernel) q2969 (directPush (x:=rawCell3275) (by decide +kernel) q2970 (directPush (x:=rawCell3276) (by decide +kernel) q2971 (directPush (x:=rawCell3277) (by decide +kernel) q2972 (directPush (x:=rawCell3278) (by decide +kernel) q2973 (directPush (x:=rawCell3279) (by decide +kernel) q2974 (directPush (x:=rawCell3280) (by decide +kernel) q2975 (directPush (x:=rawCell3281) (by decide +kernel) q2976 (directPush (x:=rawCell3282) (by decide +kernel) q2977 (directPush (x:=rawCell3283) (by decide +kernel) q2978 (directPush (x:=rawCell3284) (by decide +kernel) q2979 (directPush (x:=rawCell3285) (by decide +kernel) q2980 (directPush (x:=rawCell3286) (by decide +kernel) q2981 (directPush (x:=rawCell3287) (by decide +kernel) q2982 (directPush (x:=rawCell3288) (by decide +kernel) q2983 (directPush (x:=rawCell3289) (by decide +kernel) q2984 (directPush (x:=rawCell3290) (by decide +kernel) q2985 (directPush (x:=rawCell3291) (by decide +kernel) q2986 (directPush (x:=rawCell3292) (by decide +kernel) q2987 (directPush (x:=rawCell3293) (by decide +kernel) q2988 (directPush (x:=rawCell3294) (by decide +kernel) q2989 (directPush (x:=rawCell3295) (by decide +kernel) q2990 (directPush (x:=rawCell3296) (by decide +kernel) q2991 (directPush (x:=rawCell3297) (by decide +kernel) q2992 (directPush (x:=rawCell3298) (by decide +kernel) q2993 (directPush (x:=rawCell3299) (by decide +kernel) q2994 (directPush (x:=rawCell3300) (by decide +kernel) q2995 (directPush (x:=rawCell3301) (by decide +kernel) q2996 (directPush (x:=rawCell3302) (by decide +kernel) q2997 (directPush (x:=rawCell3303) (by decide +kernel) q2998 (directPush (x:=rawCell3304) (by decide +kernel) q2999 (directPush (x:=rawCell3305) (by decide +kernel) q3000 (directPush (x:=rawCell3306) (by decide +kernel) q3001 (directPush (x:=rawCell3307) (by decide +kernel) q3002 (directPush (x:=rawCell3308) (by decide +kernel) q3003 (directPush (x:=rawCell3309) (by decide +kernel) q3004 (directPush (x:=rawCell3310) (by decide +kernel) q3005 (directPush (x:=rawCell3311) (by decide +kernel) q3006 (directPush (x:=rawCell3312) (by decide +kernel) q3007 (directPush (x:=rawCell3313) (by decide +kernel) q3008 (directPush (x:=rawCell3314) (by decide +kernel) q3009 (directPush (x:=rawCell3315) (by decide +kernel) q3010 (directPush (x:=rawCell3316) (by decide +kernel) q3011 (directPush (x:=rawCell3317) (by decide +kernel) q3012 (directPush (x:=rawCell3318) (by decide +kernel) q3013 (directPush (x:=rawCell3319) (by decide +kernel) q3014 (directPush (x:=rawCell3320) (by decide +kernel) q3015 (directPush (x:=rawCell3321) (by decide +kernel) q3016 (directPush (x:=rawCell3322) (by decide +kernel) q3017 (directPush (x:=rawCell3323) (by decide +kernel) q3018 (directPush (x:=rawCell3324) (by decide +kernel) q3019 (directPush (x:=rawCell3325) (by decide +kernel) q3020 (directPush (x:=rawCell3326) (by decide +kernel) q3021 (directPush (x:=rawCell3327) (by decide +kernel) q3022 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3023 : Good s t3023 := shift hs t3023 35184373138496 0x2f40074e500030008ad0057d7000e000a2200583a001900090900585e001300290b0031a5001a002548003202001a0021e50032040015002951003333001a0025ff0032ea000100280e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3024 : Good s t3024 := shift hs t3024 35184373138464 0x1280074e500080001ff0057d700050002cc0057fa001c0002f400583a000900023700585e001200061200323f00150007d8003192000a0008bc003290000f0008e70031f400180008ad003202000d0007a3003204001a000a2f0032a90007000a1700321e000500091f0032480002000a2200333300160009090032ea000d00090f0033b6000d0025640016ab001800290b0012d8001700261300130d000f0025480017b800090021e50013d100130021830017f6001300294a0017f4001b0026230013bb0013002634001826001400295100235e00050025ff001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3025 : Good s t3025 := shift hs t3025 35184373138464 0x18300587b00100001ff0057d7000a0002cc0057fa00180002f400583a001700023700585e000a00041100349f000700061200323f00120007de0031ac001d0006630031a800030007d800319200120007e00031cd00090006cb0031ba00120008b70031a600180009f70031a5000d000a8b0031db00190009030031f900020008bc003290001e0008e70031f4000f0008ad00320200160007a30032040010000a2f0032a90003000a1700321e000d00091f0032480018000a2200333300080009090032ea000d00090f0033b6001d0025640016ab000600256700127c00030021590012fc000600290b0012d8001200261300130d0017002962001a5b00090025ef0015e2001b0025fb001a8900020021e50013d100020021830017f6000b00294a0017f400010026230013bb0003002634001826000b00295100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3026 : Good s t3026 := shift hs t3026 35184373139457 0x30e0074e500030008de0057d7000e00091f00583a0019000a2400585e00130029780031a5001a0021bc003202001a0025920032040015002623003333001a0026340032ea000100298d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3027 : Good s t3027 := shift hs t3027 35184373139488 0x2cc0074e500030008e70057d7000e000a1700583a001900091f00585e001300294e0031a5001a002584003202001a0021bc003204001500294a003333001a0026230032ea00010026340033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3028 : Good s t3028 := shift hs t3028 35184373139456 0x1d00074e500080002cb0057d700050004120057fa001c0002cc00583a000900030e00585e001200060400323f001500095f003192000a000a27003290000f000a1c0031f400180008e7003202000d0008de003204001a000ade0032a90007000a2f00321e0005000a2d0032480002000a17003333001600091f0032ea000d000a240033b6000d0028ab0016ab001800294e0012d8001700297800130d000f0025840017b800090021bc0013d100130025920017f6001300295d0017f4001b0026b20013bb0013002972001826001400294a00235e0005002623001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3029 : Good s t3029 := shift hs t3029 35184373139456 0x25100587b00100002cb0057d7000a0004120057fa00180002cc00583a001700030e00585e000a00041f00349f000700060400323f00120009340031ac001d0008020031a8000300095f00319200120007d80031cd00090008200031ba0012000a0e0031a60018000ad50031a5000d0009f70031db0019000a0d0031f90002000a27003290001e000a1c0031f4000f0008e700320200160008de0032040010000ade0032a90003000a2f00321e000d000a2d0032480018000a17003333000800091f0032ea000d000a240033b6001d0028ab0016ab000600251000127c00030025770012fc000600294e0012d8001200297800130d001700290b001a5b00090026130015e2001b00292b001a8900020021bc0013d100020025920017f6000b00295d0017f400010026b20013bb0003002972001826000b00294a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3030 : Good s t3030 := shift hs t3030 35184373140480 0x4120074e50003000a1c0057d7000e000a2f00583a0019000a2d00585e0013002d250031a5001a0025a7003202001a002679003204001500295d003333001a0026b20032ea00010029720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3031 : Good s t3031 := shift hs t3031 35184373139456 0x1d00074e500020004040057e4001c0002cb0057d700040004120057fa001b0002cc00583a001600030e00585e000d00041f00349f001500060400323f000a0009340031ac000a00095f0031920015000a0e0031a600180009f70031db0005000a0d0031f90002000a270032900013000a1c0031f400090008e700320200180008de0032040011000ade0032a90014000a2f00321e0002000a2d003248000c000a17003333000600091f0032ea000b000a240033b6000b0028ab0016ab0007002d250016fc001800290b001a5b001b0026130015e2001300292b001a8900140025a700139a001800267900139700110025840017b8000e0021bc0013d1000b0025920017f6000b00295d0017f4001c0026b20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3032 : Good s t3032 := Bundle.recover ready fiveMask_ok wiredM22R28S0 45 (by decide) t3032 q384 (by decide +kernel) (by decide +kernel)
lemma q3033 : Good s t3033 := Bundle.recover ready fiveMask_ok wiredM22R28S0 50 (by decide) t3033 q381 (by decide +kernel) (by decide +kernel)
lemma q3034 : Good s t3034 := shift hs t3034 35184373170178 0x3020074e500030009f20057d7000e00091e00583a0019000a1900585e001300251f0031a5001a0025eb003202001a00294600320400150025e5003333001a0026440032ea000100295b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3035 : Good s t3035 := shift hs t3035 35184373170209 0x2140074e500030008e30057d7000e0008f700583a001900091e00585e00130021590031a5001a002607003202001a0025eb00320400150025fc003333001a0025e50032ea00010026440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3036 : Good s t3036 := shift hs t3036 35184373170240 0x2c60074e500030009ef0057d7000e000a1600583a00190008f700585e00130025670031a5001a002920003202001a0026070032040015002931003333001a0025fc0032ea00010025e50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3037 : Good s t3037 := shift hs t3037 35184373170208 0x11b0074e500080002aa0057d700050001ff0057fa001c0002c600583a000900021400585e001200060500323f0015000663003192000a000a30003290000f0008bc0031f400180009ef003202000d0008e3003204001a0008e70032a900070008ad00321e00050007a30032480002000a1600333300160008f70032ea000d00091e0033b6000d0028b50016ab00180025670012d8001700215900130d000f0029200017b800090026070013d100130025eb0017f600130025480017f4001b0021e50013bb0013002183001826001400293100235e00050025fc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3038 : Good s t3038 := shift hs t3038 35184373170208 0x17a00587b00100002aa0057d7000a0001ff0057fa00180002c600583a001700021400585e000a00041e00349f000700060500323f00120007ba0031ac001d0007c40031a8000300066300319200120007e90031cd00090006ab0031ba00120009f40031a600180008b70031a5000d0009e30031db00190008e80031f90002000a30003290001e0008bc0031f4000f0009ef00320200160008e300320400100008e70032a900030008ad00321e000d0007a30032480018000a1600333300080008f70032ea000d00091e0033b6001d0028b50016ab00060028f100127c00030025e60012fc00060025670012d8001200215900130d001700293f001a5b00090025dd0015e2001b0025ca001a8900020026070013d100020025eb0017f6000b0025480017f400010021e50013bb0003002183001826000b00293100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3039 : Good s t3039 := shift hs t3039 35184373171201 0x21a0074e500030008f50057d7000e0007a300583a00190008c400585e00130025770031a5001a0021ab003202001a0025a800320400150021e5003333001a0021830032ea00010025b00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3040 : Good s t3040 := shift hs t3040 35184373171232 0x1ff0074e500030008bc0057d7000e0008ad00583a00190007a300585e00130025100031a5001a00256a003202001a0021ab0032040015002548003333001a0021e50032ea00010021830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3041 : Good s t3041 := shift hs t3041 35184373171200 0x1250074e500080002ce0057d700050002cb0057fa001c0001ff00583a000900021a00585e001200049800323f0015000802003192000a000a18003290000f000a270031f400180008bc003202000d0008f5003204001a000a1c0032a900070008e700321e00050008de00324800020008ad00333300160007a30032ea000d0008c40033b6000d0028b00016ab00180025100012d8001700257700130d000f00256a0017b800090021ab0013d100130025a80017f600130025840017f4001b0021bc0013bb0013002592001826001400254800235e00050021e5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3042 : Good s t3042 := shift hs t3042 35184373171200 0x18f00587b00100002ce0057d7000a0002cb0057fa00180001ff00583a001700021a00585e000a0002e100349f000700049800323f00120007db0031ac001d0007f70031a8000300080200319200120006630031cd00090006ac0031ba00120009eb0031a60018000a0e0031a5000d0008b70031db00190008bd0031f90002000a18003290001e000a270031f4000f0008bc00320200160008f50032040010000a1c0032a900030008e700321e000d0008de00324800180008ad00333300080007a30032ea000d0008c40033b6001d0028b00016ab000600255400127c00030025940012fc00060025100012d8001200257700130d0017002567001a5b00090021590015e2001b00251f001a8900020021ab0013d100020025a80017f6000b0025840017f400010021bc0013bb0003002592001826000b00254800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3043 : Good s t3043 := shift hs t3043 35184373172224 0x2cb0074e50003000a270057d7000e0008e700583a00190008de00585e001300298b0031a5001a0025b4003202001a00264c0032040015002584003333001a0021bc0032ea00010025920033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3044 : Good s t3044 := shift hs t3044 35184373171200 0x1250074e500020002ba0057e4001c0002ce0057d700040002cb0057fa001b0001ff00583a001600021a00585e000d0002e100349f001500049800323f000a0007db0031ac000a00080200319200150009eb0031a600180008b70031db00050008bd0031f90002000a180032900013000a270031f400090008bc00320200180008f50032040011000a1c0032a900140008e700321e00020008de003248000c0008ad00333300060007a30032ea000b0008c40033b6000b0028b00016ab000700298b0016fc0018002567001a5b001b0021590015e2001300251f001a8900140025b400139a001800264c001397001100256a0017b8000e0021ab0013d1000b0025a80017f6000b0025840017f4001c0021bc0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3045 : Good s t3045 := Bundle.recover ready fiveMask_ok wiredM22R28S0 55 (by decide) t3045 q364 (by decide +kernel) (by decide +kernel)
lemma q3046 : Good s t3046 := Bundle.recover ready fiveMask_ok wiredM22R28S1 0 (by decide) t3046 q348 (by decide +kernel) (by decide +kernel)
lemma q3047 : Good s t3047 := Bundle.recover ready fiveMask_ok wiredM22R28S1 5 (by decide) t3047 q267 (by decide +kernel) (by decide +kernel)
lemma q3048 : Good s t3048 := shift hs t3048 35184373202945 0x2ea0074e50003000a1d0057d7000e0008e300583a00190009f200585e00130025940031a5001a0025a4003202001a0029190032040015002607003333001a0025eb0032ea00010029460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3049 : Good s t3049 := shift hs t3049 35184373202976 0x2aa0074e50003000a300057d7000e0009ef00583a00190008e300585e00130025540031a5001a00291a003202001a0025a40032040015002920003333001a0026070032ea00010025eb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3050 : Good s t3050 := shift hs t3050 35184373202944 0x1c40074e500080003fb0057d700050002ce0057fa001c0002aa00583a00090002ea00585e001200061500323f00150007f7003192000a000adb003290000f000a180031f40018000a30003202000d000a1d003204001a000a270032a900070008bc00321e00050008f500324800020009ef00333300160008e30032ea000d0009f20033b6000d002c210016ab00180025540012d8001700259400130d000f00291a0017b800090025a40013d100130029190017f6001300256a0017f4001b0021ab0013bb00130025a8001826001400292000235e0005002607001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3051 : Good s t3051 := shift hs t3051 35184373202944 0x24800587b00100003fb0057d7000a0002ce0057fa00180002aa00583a00170002ea00585e000a00040d00349f000700061500323f001200090e0031ac001d0009780031a800030007f700319200120007c40031cd000900080b0031ba0012000ac70031a600180009eb0031a5000d0009f40031db00190009f60031f90002000adb003290001e000a180031f4000f000a300032020016000a1d0032040010000a270032a900030008bc00321e000d0008f500324800180009ef00333300080008e30032ea000d0009f20033b6001d002c210016ab00060028b200127c000300290c0012fc00060025540012d8001200259400130d00170028f1001a5b00090025e60015e2001b0028d7001a8900020025a40013d100020029190017f6000b00256a0017f400010021ab0013bb00030025a8001826000b00292000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3052 : Good s t3052 := shift hs t3052 35184373203968 0x2ce0074e50003000a180057d7000e0008bc00583a00190008f500585e00130029160031a5001a0025d0003202001a002655003204001500256a003333001a0021ab0032ea00010025a80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3053 : Good s t3053 := shift hs t3053 35184373202944 0x1c40074e500020003ee0057e4001c0003fb0057d700040002ce0057fa001b0002aa00583a00160002ea00585e000d00040d00349f001500061500323f000a00090e0031ac000a0007f70031920015000ac70031a600180009f40031db00050009f60031f90002000adb0032900013000a180031f40009000a300032020018000a1d0032040011000a270032a900140008bc00321e00020008f5003248000c0009ef00333300060008e30032ea000b0009f20033b6000b002c210016ab00070029160016fc00180028f1001a5b001b0025e60015e200130028d7001a8900140025d000139a0018002655001397001100291a0017b8000e0025a40013d1000b0029190017f6000b00256a0017f4001c0021ab0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3054 : Good s t3054 := Bundle.recover ready fiveMask_ok wiredM22R28S1 10 (by decide) t3054 q260 (by decide +kernel) (by decide +kernel)
lemma q3055 : Good s t3055 := Bundle.recover ready fiveMask_ok wiredM22R28S1 15 (by decide) t3055 q261 (by decide +kernel) (by decide +kernel)
lemma q3056 : Good s t3056 := Bundle.recover ready fiveMask_ok wiredM22R28S1 20 (by decide) t3056 q234 (by decide +kernel) (by decide +kernel)
lemma q3057 : Good s t3057 := Bundle.recover ready fiveMask_ok wiredM22R28S1 25 (by decide) t3057 q236 (by decide +kernel) (by decide +kernel)
lemma q3058 : Good s t3058 := shift hs t3058 35184373235712 0x3fb0074e50003000adb0057d7000e000a3000583a0019000a1d00585e00130029150031a5001a0029b1003202001a0029ef003204001500291a003333001a0025a40032ea00010029190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3059 : Good s t3059 := Bundle.recover ready fiveMask_ok wiredM22R28S1 30 (by decide) t3059 q237 (by decide +kernel) (by decide +kernel)
lemma q3060 : Good s t3060 := Bundle.recover ready fiveMask_ok wiredM22R28S1 35 (by decide) t3060 q238 (by decide +kernel) (by decide +kernel)
lemma q3061 : Good s t3061 := Bundle.recover ready fiveMask_ok wiredM22R28S1 40 (by decide) t3061 q239 (by decide +kernel) (by decide +kernel)
lemma q3062 : Good s t3062 := Bundle.recover ready fiveMask_ok wiredM22R28S1 45 (by decide) t3062 q506 (by decide +kernel) (by decide +kernel)
lemma q3063 : Good s t3063 := Bundle.recover ready fiveMask_ok wiredM22R28S1 50 (by decide) t3063 q241 (by decide +kernel) (by decide +kernel)
lemma q3064 : Good s t3064 := Bundle.recover ready fiveMask_ok wiredM22R28S1 55 (by decide) t3064 q505 (by decide +kernel) (by decide +kernel)
lemma q3065 : Good s t3065 := shift hs t3065 35184374186017 0x3a10074e500030008e80057d7000e000a9700583a0019000aa300585e00130025ed0031a5001a0025dd003202001a0025ca0032040015002b8c003333001a002b770032ea0001002bb20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3066 : Good s t3066 := shift hs t3066 35184374186048 0x4bf0074e500030009e30057d7000e000b1b00583a0019000a9700585e00130029320031a5001a00293f003202001a0025dd0032040015002e3c003333001a002b8c0032ea0001002b770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3067 : Good s t3067 := shift hs t3067 35184374186016 0x23f0074e500080002b10057d700050002d50057fa001c0004bf00583a00090003a100585e001200075100323f00150007de003192000a0009f4003290000f0008b70031f400180009e3003202000d0008e8003204001a0009f70032a90007000a8b00321e00050009030032480002000b1b0033330016000a970032ea000d000aa30033b6000d002a020016ab00180029320012d800170025ed00130d000f00293f0017b800090025dd0013d100130025ca0017f600130029620017f4001b0025ef0013bb00130025fb0018260014002e3c00235e0005002b8c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3068 : Good s t3068 := shift hs t3068 35184374187009 0x30b0074e500030008bd0057d7000e00090300583a0019000a0c00585e001300292d0031a5001a002159003202001a00251f00320400150025ef003333001a0025fb0032ea0001002b1e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3069 : Good s t3069 := shift hs t3069 35184374187040 0x2d50074e500030008b70057d7000e000a8b00583a001900090300585e00130028f40031a5001a002567003202001a0021590032040015002962003333001a0025ef0032ea00010025fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3070 : Good s t3070 := shift hs t3070 35184374187008 0x25700587b00100002ba0057d7000a0004040057fa00180002d500583a001700030b00585e000a00041800349f00070005ed00323f001200095a0031ac001d0007db0031a8000300093400319200120007de0031cd00090007ee0031ba00120009db0031a60018000ad20031a5000d000a1a0031db0019000a820031f900020009eb003290001e000a0e0031f4000f0008b700320200160008bd0032040010000ad50032a900030009f700321e000d000a0d0032480018000a8b00333300080009030032ea000d000a0c0033b6001d0028e10016ab000600256400127c000300256b0012fc00060028f40012d8001200292d00130d0017002932001a5b00090025ed0015e2001b0028f8001a8900020021590013d1000200251f0017f6000b00290b0017f400010026130013bb000300292b001826000b00296200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3071 : Good s t3071 := shift hs t3071 35184374188032 0x4040074e50003000a0e0057d7000e0009f700583a0019000a0d00585e0013002cf90031a5001a002510003202001a002577003204001500290b003333001a0026130032ea000100292b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3072 : Good s t3072 := shift hs t3072 35184374187008 0x1d30074e5000200040f0057e4001c0002ba0057d700040004040057fa001b0002d500583a001600030b00585e000d00041800349f00150005ed00323f000a00095a0031ac000a00093400319200150009db0031a60018000a1a0031db0005000a820031f900020009eb0032900013000a0e0031f400090008b700320200180008bd0032040011000ad50032a900140009f700321e0002000a0d003248000c000a8b00333300060009030032ea000b000a0c0033b6000b0028e10016ab0007002cf90016fc0018002932001a5b001b0025ed0015e200130028f8001a89001400251000139a001800257700139700110025670017b8000e0021590013d1000b00251f0017f6000b00290b0017f4001c0026130013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3073 : Good s t3073 := Bundle.recover ready fiveMask_ok wiredM22R28S2 0 (by decide) t3073 q225 (by decide +kernel) (by decide +kernel)
lemma q3074 : Good s t3074 := Bundle.recover ready fiveMask_ok wiredM22R28S2 5 (by decide) t3074 q220 (by decide +kernel) (by decide +kernel)
lemma q3075 : Good s t3075 := Bundle.recover ready fiveMask_ok wiredM22R28S2 10 (by decide) t3075 q222 (by decide +kernel) (by decide +kernel)
lemma q3076 : Good s t3076 := Bundle.recover ready fiveMask_ok wiredM22R28S2 15 (by decide) t3076 q595 (by decide +kernel) (by decide +kernel)
lemma q3077 : Good s t3077 := shift hs t3077 35184374218753 0x2e00074e500030009f60057d7000e0008e800583a0019000a0b00585e001300256b0031a5001a0025e6003202001a0028d700320400150025dd003333001a0025ca0032ea00010029300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3078 : Good s t3078 := shift hs t3078 35184374218784 0x2b10074e500030009f40057d7000e0009e300583a00190008e800585e00130025640031a5001a0028f1003202001a0025e6003204001500293f003333001a0025dd0032ea00010025ca0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3079 : Good s t3079 := shift hs t3079 35184374218752 0x23c00587b00100003ee0057d7000a0002ba0057fa00180002b100583a00170002e000585e000a0003fd00349f000700060300323f00120009160031ac001d00090e0031a800030007db00319200120007ba0031cd00090007eb0031ba0012000abf0031a600180009db0031a5000d000a040031db00190009f50031f90002000ac7003290001e0009eb0031f4000f0009f400320200160009f60032040010000a0e0032a900030008b700321e000d0008bd00324800180009e300333300080008e80032ea000d000a0b0033b6001d002c270016ab00060028b500127c00030028ec0012fc00060025640012d8001200256b00130d00170028f9001a5b00090025e20015e2001b002933001a8900020025e60013d100020028d70017f6000b0025670017f400010021590013bb000300251f001826000b00293f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3080 : Good s t3080 := shift hs t3080 35184374219776 0x2ba0074e500030009eb0057d7000e0008b700583a00190008bd00585e00130028ab0031a5001a002554003202001a0025940032040015002567003333001a0021590032ea000100251f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3081 : Good s t3081 := shift hs t3081 35184374218752 0x1c00074e500020003f20057e4001c0003ee0057d700040002ba0057fa001b0002b100583a00160002e000585e000d0003fd00349f001500060300323f000a0009160031ac000a0007db0031920015000abf0031a60018000a040031db00050009f50031f90002000ac700329000130009eb0031f400090009f400320200180009f60032040011000a0e0032a900140008b700321e00020008bd003248000c0009e300333300060008e80032ea000b000a0b0033b6000b002c270016ab00070028ab0016fc00180028f9001a5b001b0025e20015e20013002933001a89001400255400139a001800259400139700110028f10017b8000e0025e60013d1000b0028d70017f6000b0025670017f4001c0021590013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3082 : Good s t3082 := Bundle.recover ready fiveMask_ok wiredM22R28S2 20 (by decide) t3082 q203 (by decide +kernel) (by decide +kernel)
lemma q3083 : Good s t3083 := Bundle.recover ready fiveMask_ok wiredM22R28S2 25 (by decide) t3083 q200 (by decide +kernel) (by decide +kernel)
lemma q3084 : Good s t3084 := Bundle.recover ready fiveMask_ok wiredM22R28S2 30 (by decide) t3084 q197 (by decide +kernel) (by decide +kernel)
lemma q3085 : Good s t3085 := Bundle.recover ready fiveMask_ok wiredM22R28S2 35 (by decide) t3085 q512 (by decide +kernel) (by decide +kernel)
lemma q3086 : Good s t3086 := shift hs t3086 35184374251520 0x3ee0074e50003000ac70057d7000e0009f400583a00190009f600585e00130028b00031a5001a0028b2003202001a00290c00320400150028f1003333001a0025e60032ea00010028d70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells52 : List ℕ := [rawCell3328, rawCell3329, rawCell3330, rawCell3331, rawCell3332, rawCell3333, rawCell3334, rawCell3335, rawCell3336, rawCell3337, rawCell3338, rawCell3339, rawCell3340, rawCell3341, rawCell3342, rawCell3343, rawCell3344, rawCell3345, rawCell3346, rawCell3347, rawCell3348, rawCell3349, rawCell3350, rawCell3351, rawCell3352, rawCell3353, rawCell3354, rawCell3355, rawCell3356, rawCell3357, rawCell3358, rawCell3359, rawCell3360, rawCell3361, rawCell3362, rawCell3363, rawCell3364, rawCell3365, rawCell3366, rawCell3367, rawCell3368, rawCell3369, rawCell3370, rawCell3371, rawCell3372, rawCell3373, rawCell3374, rawCell3375, rawCell3376, rawCell3377, rawCell3378, rawCell3379, rawCell3380, rawCell3381, rawCell3382, rawCell3383, rawCell3384, rawCell3385, rawCell3386, rawCell3387, rawCell3388, rawCell3389, rawCell3390, rawCell3391]
def group52 : Short.Bucket s stream stride := ⟨cells52,by decide +kernel,directPush (x:=rawCell3328) (by decide +kernel) q3023 (directPush (x:=rawCell3329) (by decide +kernel) q3024 (directPush (x:=rawCell3330) (by decide +kernel) q3025 (directPush (x:=rawCell3331) (by decide +kernel) q3026 (directPush (x:=rawCell3332) (by decide +kernel) q3027 (directPush (x:=rawCell3333) (by decide +kernel) q3028 (directPush (x:=rawCell3334) (by decide +kernel) q3029 (directPush (x:=rawCell3335) (by decide +kernel) q3030 (directPush (x:=rawCell3336) (by decide +kernel) q3031 (directPush (x:=rawCell3337) (by decide +kernel) q3032 (directPush (x:=rawCell3338) (by decide +kernel) q3033 (directPush (x:=rawCell3339) (by decide +kernel) q3034 (directPush (x:=rawCell3340) (by decide +kernel) q3035 (directPush (x:=rawCell3341) (by decide +kernel) q3036 (directPush (x:=rawCell3342) (by decide +kernel) q3037 (directPush (x:=rawCell3343) (by decide +kernel) q3038 (directPush (x:=rawCell3344) (by decide +kernel) q3039 (directPush (x:=rawCell3345) (by decide +kernel) q3040 (directPush (x:=rawCell3346) (by decide +kernel) q3041 (directPush (x:=rawCell3347) (by decide +kernel) q3042 (directPush (x:=rawCell3348) (by decide +kernel) q3043 (directPush (x:=rawCell3349) (by decide +kernel) q3044 (directPush (x:=rawCell3350) (by decide +kernel) q3045 (directPush (x:=rawCell3351) (by decide +kernel) q3046 (directPush (x:=rawCell3352) (by decide +kernel) q3047 (directPush (x:=rawCell3353) (by decide +kernel) q3048 (directPush (x:=rawCell3354) (by decide +kernel) q3049 (directPush (x:=rawCell3355) (by decide +kernel) q3050 (directPush (x:=rawCell3356) (by decide +kernel) q3051 (directPush (x:=rawCell3357) (by decide +kernel) q3052 (directPush (x:=rawCell3358) (by decide +kernel) q3053 (directPush (x:=rawCell3359) (by decide +kernel) q3054 (directPush (x:=rawCell3360) (by decide +kernel) q3055 (directPush (x:=rawCell3361) (by decide +kernel) q3056 (directPush (x:=rawCell3362) (by decide +kernel) q3057 (directPush (x:=rawCell3363) (by decide +kernel) q3058 (directPush (x:=rawCell3364) (by decide +kernel) q3059 (directPush (x:=rawCell3365) (by decide +kernel) q3060 (directPush (x:=rawCell3366) (by decide +kernel) q3061 (directPush (x:=rawCell3367) (by decide +kernel) q3062 (directPush (x:=rawCell3368) (by decide +kernel) q3063 (directPush (x:=rawCell3369) (by decide +kernel) q3064 (directPush (x:=rawCell3370) (by decide +kernel) q3065 (directPush (x:=rawCell3371) (by decide +kernel) q3066 (directPush (x:=rawCell3372) (by decide +kernel) q3067 (directPush (x:=rawCell3373) (by decide +kernel) q3068 (directPush (x:=rawCell3374) (by decide +kernel) q3069 (directPush (x:=rawCell3375) (by decide +kernel) q3070 (directPush (x:=rawCell3376) (by decide +kernel) q3071 (directPush (x:=rawCell3377) (by decide +kernel) q3072 (directPush (x:=rawCell3378) (by decide +kernel) q3073 (directPush (x:=rawCell3379) (by decide +kernel) q3074 (directPush (x:=rawCell3380) (by decide +kernel) q3075 (directPush (x:=rawCell3381) (by decide +kernel) q3076 (directPush (x:=rawCell3382) (by decide +kernel) q3077 (directPush (x:=rawCell3383) (by decide +kernel) q3078 (directPush (x:=rawCell3384) (by decide +kernel) q3079 (directPush (x:=rawCell3385) (by decide +kernel) q3080 (directPush (x:=rawCell3386) (by decide +kernel) q3081 (directPush (x:=rawCell3387) (by decide +kernel) q3082 (directPush (x:=rawCell3388) (by decide +kernel) q3083 (directPush (x:=rawCell3389) (by decide +kernel) q3084 (directPush (x:=rawCell3390) (by decide +kernel) q3085 (directPush (x:=rawCell3391) (by decide +kernel) q3086 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3087 : Good s t3087 := Bundle.recover ready fiveMask_ok wiredM22R28S2 40 (by decide) t3087 q193 (by decide +kernel) (by decide +kernel)
lemma q3088 : Good s t3088 := Bundle.recover ready fiveMask_ok wiredM22R28S2 45 (by decide) t3088 q190 (by decide +kernel) (by decide +kernel)
lemma q3089 : Good s t3089 := Bundle.recover ready fiveMask_ok wiredM22R28S2 50 (by decide) t3089 q171 (by decide +kernel) (by decide +kernel)
lemma q3090 : Good s t3090 := Bundle.recover ready fiveMask_ok wiredM22R28S2 55 (by decide) t3090 q172 (by decide +kernel) (by decide +kernel)
lemma q3091 : Good s t3091 := Bundle.recover ready fiveMask_ok wiredM22R28S3 0 (by decide) t3091 p68 (by decide +kernel) (by decide +kernel)
lemma q3092 : Good s t3092 := Bundle.recover ready fiveMask_ok wiredM22R28S3 5 (by decide) t3092 q168 (by decide +kernel) (by decide +kernel)
lemma q3093 : Good s t3093 := Bundle.recover ready fiveMask_ok wiredM22R28S3 10 (by decide) t3093 q504 (by decide +kernel) (by decide +kernel)
lemma q3094 : Good s t3094 := Bundle.recover ready fiveMask_ok wiredM22R28S3 15 (by decide) t3094 p70 (by decide +kernel) (by decide +kernel)
lemma q3095 : Good s t3095 := Bundle.recover ready fiveMask_ok wiredM22R28S3 20 (by decide) t3095 p71 (by decide +kernel) (by decide +kernel)
lemma q3096 : Good s t3096 := shift hs t3096 35184375234561 0x5110074e500030009f50057d7000e000abb00583a0019000b2b00585e0013002ad40031a5001a0025e2003202001a0029330032040015002bc6003333001a002ba60032ea0001002e460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3097 : Good s t3097 := shift hs t3097 35184375234592 0x4f70074e50003000a040057d7000e000b2c00583a0019000abb00585e0013002a960031a5001a0028f9003202001a0025e20032040015002e4d003333001a002bc60032ea0001002ba60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3098 : Good s t3098 := shift hs t3098 35184375234560 0x35e0074e500080003f20057d7000500040f0057fa001c0004f700583a000900051100585e001200080300323f001500095a003192000a000abf003290000f0009db0031f40018000a04003202000d0009f5003204001a000ad20032a90007000a1a00321e0005000a820032480002000b2c0033330016000abb0032ea000d000b2b0033b6000d002f210016ab0018002a960012d80017002ad400130d000f0028f90017b800090025e20013d100130029330017f600130029320017f4001b0025ed0013bb00130028f80018260014002e4d00235e0005002bc6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3099 : Good s t3099 := shift hs t3099 35184375234560 0x37700587b00100003f20057d7000a00040f0057fa00180004f700583a001700051100585e000a00068800349f000700080300323f0012000b5d0031ac001d0009160031a8000300095a00319200120009960031cd00090009680031ba0012000ae80031a60018000b210031a5000d000b6e0031db0019000b640031f90002000abf003290001e0009db0031f4000f000a0400320200160009f50032040010000ad20032a90003000a1a00321e000d000a820032480018000b2c0033330008000abb0032ea000d000b2b0033b6001d002f210016ab0006002a0200127c0003002a870012fc0006002a960012d80012002ad400130d0017002ee9001a5b0009002d3d0015e2001b002e9e001a8900020025e20013d100020029330017f6000b0029320017f400010025ed0013bb00030028f8001826000b002e4d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3100 : Good s t3100 := shift hs t3100 35184375235584 0x40f0074e500030009db0057d7000e000a1a00583a0019000a8200585e0013002d730031a5001a002564003202001a00256b0032040015002932003333001a0025ed0032ea00010028f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3101 : Good s t3101 := shift hs t3101 35184375234560 0x35e0074e5000200079d0057e4001c0003f20057d7000400040f0057fa001b0004f700583a001600051100585e000d00068800349f001500080300323f000a000b5d0031ac000a00095a0031920015000ae80031a60018000b6e0031db0005000b640031f90002000abf00329000130009db0031f40009000a0400320200180009f50032040011000ad20032a90014000a1a00321e0002000a82003248000c000b2c0033330006000abb0032ea000b000b2b0033b6000b002f210016ab0007002d730016fc0018002ee9001a5b001b002d3d0015e20013002e9e001a89001400256400139a001800256b00139700110028f90017b8000e0025e20013d1000b0029330017f6000b0029320017f4001c0025ed0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3102 : Good s t3102 := Bundle.recover ready fiveMask_ok wiredM22R28S3 25 (by decide) t3102 q179 (by decide +kernel) (by decide +kernel)
lemma q3103 : Good s t3103 := Bundle.recover ready fiveMask_ok wiredM22R28S3 30 (by decide) t3103 q180 (by decide +kernel) (by decide +kernel)
lemma q3104 : Good s t3104 := Bundle.recover ready fiveMask_ok wiredM22R28S3 35 (by decide) t3104 q181 (by decide +kernel) (by decide +kernel)
lemma q3105 : Good s t3105 := Bundle.recover ready fiveMask_ok wiredM22R28S3 40 (by decide) t3105 q511 (by decide +kernel) (by decide +kernel)
lemma q3106 : Good s t3106 := Bundle.recover ready fiveMask_ok wiredM22R28S3 45 (by decide) t3106 q183 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
