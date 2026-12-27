module
public import FirstSliceBulk019M00104
meta import FirstSliceSwitch019D
public import FirstSliceTightDigit019
meta import FirstSliceTightDigit019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell13263 : ℕ := by
  run_tac
    let w := short (thin 10 0x28c401a5b94e31f2b2a6e54d35a0d1ce41a3a482aa87068f1a00a8ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11635 : ℕ := Short.expand stream stride rawCell13263
noncomputable def rawCell13264 : ℕ := by
  run_tac
    let w := short (thin 10 0x199401b4300e5bc032d7804e51c0d48e01a95c02b3b806a52000d05001)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11636 : ℕ := Short.expand stream stride rawCell13264
noncomputable def rawCell13265 : ℕ := by
  run_tac
    let w := short (thin 10 0x207801d5700ea6b03358204cdbcad0a895a1582aa9ca56879ca0a82141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11637 : ℕ := Short.expand stream stride rawCell13265
noncomputable def rawCell13266 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b04018ac14e1e72b2a0854dbea0d162c1a60a82ada9069b76008090a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11638 : ℕ := Short.expand stream stride rawCell13266
noncomputable def rawCell13267 : ℕ := by
  run_tac
    let w := short (thin 10 0x29ac018a894e4e52b23ce54dd860d30fc1a2c582b535069b5200b6ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11639 : ℕ := Short.expand stream stride rawCell13267
noncomputable def rawCell13268 : ℕ := by
  run_tac
    let w := short (thin 10 0x19651c5a14e9042b323a54e20e0d36141a6ca82b16f069c5e00ca2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11640 : ℕ := Short.expand stream stride rawCell13268
noncomputable def rawCell13269 : ℕ := by
  run_tac
    let w := short (thin 10 0x2ab801830a0e1512b22b054d9be0d45c41a8a182ac3f068b1600b05401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11641 : ℕ := Short.expand stream stride rawCell13269
noncomputable def rawCell13270 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a251c6f94e92c2b323c54e0be0d33cc1a6b282b123069a2e00c27401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11642 : ℕ := Short.expand stream stride rawCell13270
noncomputable def rawCell13271 : ℕ := by
  run_tac
    let w := short (thin 10 0x25a401c52cae81697216054e619ad3c535a24182a0d50680fe00b38401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11643 : ℕ := Short.expand stream stride rawCell13271
noncomputable def rawCell13272 : ℕ := by
  run_tac
    let w := short (thin 10 0x229401baccae5b29730db2cc3520d28735a9c16aafcad69f39a094e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11644 : ℕ := Short.expand stream stride rawCell13272
noncomputable def rawCell13273 : ℕ := by
  run_tac
    let w := short (thin 10 0x273401d0714e7bd97335b2cd3160d33041a67a82a04f069ec1a0950c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11645 : ℕ := Short.expand stream stride rawCell13273
noncomputable def rawCell13274 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 13088)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11646 : ℕ := Short.expand stream stride rawCell13274
noncomputable def rawCell13275 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 13092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11647 : ℕ := Short.expand stream stride rawCell13275
noncomputable def rawCell13276 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 13080)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11648 : ℕ := Short.expand stream stride rawCell13276
noncomputable def rawCell13277 : ℕ := by
  run_tac
    let w := short (thin 10 0x176401c3e00e8390330e604de0a5d24d4ba52f96ada92e92aa50bbdca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11649 : ℕ := Short.expand stream stride rawCell13277
noncomputable def rawCell13278 : ℕ := by
  run_tac
    let w := short (thin 10 0x21cc01a97cae4aa972ef72cc0520d25fb5a9696aaed8d69f51a0922401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11650 : ℕ := Short.expand stream stride rawCell13278
noncomputable def rawCell13279 : ℕ := by
  run_tac
    let w := short (thin 28 0x5d90110f80161940e41c809873024adc555b8a5526514f7099709352b54be5d4e04a753a94abc9289b525b2554ad77b95a61f06218dab80a40f73969297ed4e5a5a9bb5b5b4c96a730cd52a5da2bb6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11651 : ℕ := Short.expand stream stride rawCell13279
noncomputable def rawCell13280 : ℕ := by
  run_tac
    let w := short (thin 40 0x92a0210f802a1940c41c817873014e1129d5b8a937115d253286dc52c8350a492615282a970f052b4510ac9119424ca2bce132bd26a5b297cb09c0946a752b57925c36a4a84aa95aef72f4c3e03423343a3568d0c6d480520b9564090898365ff0092fda14b4b4b76b682992d0e619a5d4bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11652 : ℕ := Short.expand stream stride rawCell13280
noncomputable def rawCell13281 : ℕ := by
  run_tac
    let w := short (thin 10 0x219401b84cae53a972bc92ccfb60d273b5a6726aaed6d69325a0cc3341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11653 : ℕ := Short.expand stream stride rawCell13281
noncomputable def rawCell13282 : ℕ := by
  run_tac
    let w := short (thin 35 0xbb200a5e40e43e00486503707205a1cc06b844b556e294dc4529b8a5ac154b814428a446509328a9b84ca949a970a5f2c67025a29d4a25e4958da92992aa55bbdcab30f80e7db060ab20d844c132ff8289ced619c9a8b9cb4e4bf6972d2d2ddadae264b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11654 : ℕ := Short.expand stream stride rawCell13282
noncomputable def rawCell13283 : ℕ := by
  run_tac
    let w := short (thin 10 0x21f001a6514e49a972a5f2ce551ad03441a03182ae72d692fda0cb4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11655 : ℕ := Short.expand stream stride rawCell13283
noncomputable def rawCell13284 : ℕ := by
  run_tac
    let w := short (thin 10 0x25e401c154ae1442b244654d2920d42335aa356aa5590682260097fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11656 : ℕ := Short.expand stream stride rawCell13284
noncomputable def rawCell13285 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ac401c9680e90c03328204db8a5d2fbcba69196b0c52e980a50cde4a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11657 : ℕ := Short.expand stream stride rawCell13285
noncomputable def rawCell13286 : ℕ := by
  run_tac
    let w := short (thin 10 0x250401b48cae6029733792cc3ee0d3d2b5a04e82a14f06825600a43401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11658 : ℕ := Short.expand stream stride rawCell13286
noncomputable def rawCell13287 : ℕ := by
  run_tac
    let w := short (thin 10 0x243001afbcae862972c052cc3aa0d01241a7a56aa91906829e0084ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11659 : ℕ := Short.expand stream stride rawCell13287
noncomputable def rawCell13288 : ℕ := by
  run_tac
    let w := short (thin 28 0x6b101125a0164e40e4860099410240fc8544010541e94f50a2b0bef2b5a465d42b94715b28a80c50a18a5b3014ad9bc95a92d0603aa0b87dc0f024812f4ad4c13a0995041b0aa8264e705123202853c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11660 : ℕ := Short.expand stream stride rawCell13288
noncomputable def rawCell13289 : ℕ := by
  run_tac
    let w := short (thin 40 0x8d96125a02a4e40c4860179410144f051c1f909079a1d0a64062008482fd0485ca122532b0dc52b4350ac92614283d2bca1453d7de5b348cb08572862b6535018ac4314a860295b3792f525a0349ab4393b68c1d50483ee0b8144099926b6037009e95a102740b2a080215500c9ce05a46401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11661 : ℕ := Short.expand stream stride rawCell13289
noncomputable def rawCell13290 : ℕ := by
  run_tac
    let w := short (thin 10 0x24e401a8514e15b2b280c54c7d60d06741a0ab82a5410682aa00939c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11662 : ℕ := Short.expand stream stride rawCell13290
noncomputable def rawCell13291 : ℕ := by
  run_tac
    let w := short (thin 35 0xd6200a4a80e49680493903721805a5040693c15507e4141e68284010a9299580d428a49850a0f4a9a851495f7970d232c615caa0ad9424062990c529980a55cde4ab49680e3eb0600a20dcc935301b82819d0602ae0881240e7a569609d02ca820e055401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11663 : ℕ := Short.expand stream stride rawCell13291
noncomputable def rawCell13292 : ℕ := by
  run_tac
    let w := short (thin 10 0x24b401c1e94e5f7972d232cc1ce0d125c1a26d82a049069e95a0827401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11664 : ℕ := Short.expand stream stride rawCell13292
noncomputable def rawCell13293 : ℕ := by
  run_tac
    let w := short (thin 10 0x24a80192994e0d42b249854ea51ad49ab5a93b6aa05106a649a080dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11665 : ℕ := Short.expand stream stride rawCell13293
noncomputable def rawCell13294 : ℕ := by
  run_tac
    let w := short (thin 10 0x240801af9cae5f697312b2cea99ad35535a9ee6ab4cad6a8f1a0986c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11666 : ℕ := Short.expand stream stride rawCell13294
noncomputable def rawCell13295 : ℕ := by
  run_tac
    let w := short (thin 10 0x232c01aedcae864972bed2cea45ad4e635a6aa6aa66506a995a0d1e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11667 : ℕ := Short.expand stream stride rawCell13295
noncomputable def rawCell13296 : ℕ := by
  run_tac
    let w := short (thin 28 0x6b80111ec0168c80e4658099020254f85563e8a52d694f38e2b0bb72b57ce5d3a694733228a76e50a1925b2fb4ad89595a651062a45abd5334f9cc692d54d4e7b9a988741ba706a61eb050cca02d32b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11668 : ℕ := Short.expand stream stride rawCell13296
noncomputable def rawCell13297 : ℕ := by
  run_tac
    let w := short (thin 40 0x279611ec02a8c80c46581790201435651e9f0a947395d78e2871f4549e04a4bf315217d2b0ee12b4418ac8c79425ad2bc71c53d76e5b2f9cb074d286664534edcac4324a85f695b12b2f4ca20340e3437fb68d522d4aa99abcb23498076b734ed09aa9a14f734b10e8034e0d0c3d605999401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11669 : ℕ := Short.expand stream stride rawCell13297
noncomputable def rawCell13298 : ℕ := by
  run_tac
    let w := short (thin 10 0x28c8019c714e3322b276e54c2b20d520b5aa7b6aa21d06a9c1a087ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11670 : ℕ := Short.expand stream stride rawCell13298
noncomputable def rawCell13299 : ℕ := by
  run_tac
    let w := short (thin 10 0x23d801ad694e5db972be72ce85dad05b41a08d82b398d69aa9a0cf7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11671 : ℕ := Short.expand stream stride rawCell13299
noncomputable def rawCell13300 : ℕ := by
  run_tac
    let w := short (thin 10 0x284c018be94e1062b231e54e61dad40e35a7fb6ab2c8d6a01da0cd3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11672 : ℕ := Short.expand stream stride rawCell13300
noncomputable def rawCell13301 : ℕ := by
  run_tac
    let w := short (thin 10 0x270801c554ae8d59721b654cd760d4f4b5a27782a649068b6600b2dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11673 : ℕ := Short.expand stream stride rawCell13301
noncomputable def rawCell13302 : ℕ := by
  run_tac
    let w := short (thin 10 0x26fc01c70cae0c02b31ab2ccd020d14c41a9e96aac3b068c920096cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11674 : ℕ := Short.expand stream stride rawCell13302
noncomputable def rawCell13303 : ℕ := by
  run_tac
    let w := short (thin 28 0x7ff0113aa01404e5e4df8099c20246fc854a1d050c520f0464311c32b62aa5d1ec2077f228afe2508300ab46acad0db29ad8d060d020b9aec0f2988133d2d4c9de09a3541b38a8268e505187602992401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11675 : ℕ := Short.expand stream stride rawCell13303
noncomputable def rawCell13304 : ℕ := by
  run_tac
    let w := short (thin 40 0x719613aa02804e5c4df8179c201486e51cdf9090e5a1d07f40650e8481f90482f2125292b00ba5355b8aca7014218a43c08c83e3865b4554b03d8406fe4535fc4ac0601488d595a1b6575b1a0300b40301580c681048d760b8a0c0904983630500a7a5a113bc0b46a80271500d1ca05b0ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11676 : ℕ := Short.expand stream stride rawCell13304
noncomputable def rawCell13305 : ℕ := by
  run_tac
    let w := short (thin 10 0x4e5182320e7f22b2fe254d36e0d1e5c1a3b882a8d5068e2a00a39401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11677 : ℕ := Short.expand stream stride rawCell13305
noncomputable def rawCell13306 : ℕ := by
  run_tac
    let w := short (thin 35 0xffe00aad80e4ea80401397737e05a70806a1b95537e414396828a1d0aa9495856e28a9c0508629098232098e19711552c4f610a3f91427f129818051a3565586d94b6c680e9b70605060d824c13182828797060ee20894c40e9e96964ef02d1aa0e1c5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11678 : ℕ := Short.expand stream stride rawCell13306
noncomputable def rawCell13307 : ℕ := by
  run_tac
    let w := short (thin 10 0x2754018c520e8e19731552cce1a0d2a041a52a82a53106a7a5a093bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11679 : ℕ := Short.expand stream stride rawCell13307
noncomputable def rawCell13308 : ℕ := by
  run_tac
    let w := short (thin 10 0x226c01a3ccae441972e4d2ccafdad0db35a5986aa818d68f9da0c7f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11680 : ℕ := Short.expand stream stride rawCell13308
noncomputable def rawCell13309 : ℕ := by
  run_tac
    let w := short (thin 10 0x13b001bd580e739032eec04d1da5d11e4ba2b996a8412e898650a55ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11681 : ℕ := Short.expand stream stride rawCell13309
noncomputable def rawCell13310 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dd80195ccae2619729572ccf15ad5546ba3326aa380d68735a0ae0b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11682 : ℕ := Short.expand stream stride rawCell13310
noncomputable def rawCell13311 : ℕ := by
  run_tac
    let w := short (thin 10 0x21a00199a94e3d897293b2cdabdad46fb5a9036aa7aad686d1a0ac4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11683 : ℕ := Short.expand stream stride rawCell13311
noncomputable def rawCell13312 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 13088)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11684 : ℕ := Short.expand stream stride rawCell13312
noncomputable def rawCell13313 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 13092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11685 : ℕ := Short.expand stream stride rawCell13313
noncomputable def rawCell13314 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 13080)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11686 : ℕ := Short.expand stream stride rawCell13314
noncomputable def rawCell13315 : ℕ := by
  run_tac
    let w := short (thin 10 0x13cc01b9d00e701032eb604cef65d0e54ba22f96a6832e881250a03ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11687 : ℕ := Short.expand stream stride rawCell13315
noncomputable def rawCell13316 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d6c01917cae20497280f2ccf4dad52deba2c76aa32cd6869da0ac2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11688 : ℕ := Short.expand stream stride rawCell13316
noncomputable def rawCell13317 : ℕ := by
  run_tac
    let w := short (thin 28 0x4f3010e74015d400e38080975b024e112d4c2a554224af29d9703952b48be5d23b4a722a94a551288d065b1024ad40795ac4ad608f5ab9e9b4f18d6934b7accb1da98ac35ba82d6657ed50ecda28cb341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11689 : ℕ := Short.expand stream stride rawCell13317
noncomputable def rawCell13318 : ℕ := by
  run_tac
    let w := short (thin 40 0x826020e74029d400c38081775b0154b529dc225910595d7eb9466152c9b7e54bfc4b247a97077b2b5d8e5cc10ca284497c53b2bc72a5b117cb04769464552b4aa25c1a0ca820495a80f2f5895a310634333b68c47ad48f4dabae934940d6b6c2cd0a96f51163b4b158683505a8cafda59d9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11690 : ℕ := Short.expand stream stride rawCell13318
noncomputable def rawCell13319 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d400194ecae22a9725512cda2dad53d6ba07d6aa2b0d6aa0b5095fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11691 : ℕ := Short.expand stream stride rawCell13319
noncomputable def rawCell13320 : ℕ := by
  run_tac
    let w := short (thin 35 0x9e600a1300e39d004750036e02059d6c06d2d4b5708954416528c2a5aa3d4b876394b04328a1125994eca91ca97045f2c51da5a1154a22a895868329881255a03cab62568ed16d61749ada06b536166a94f5ae01f5a88c6b4ea5bd5658ed2c561ae5416a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11692 : ℕ := Short.expand stream stride rawCell13320
noncomputable def rawCell13321 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ce801c224ae1ca97245f2cca61ad19bb5a36b6aa31ad6a96f50963b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11693 : ℕ := Short.expand stream stride rawCell13321
noncomputable def rawCell13322 : ℕ := by
  run_tac
    let w := short (thin 10 0x213001a3d4ae7639730432cdc29ad10635a33b6aaba4d69035a0b0b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11694 : ℕ := Short.expand stream stride rawCell13322
noncomputable def rawCell13323 : ℕ := by
  run_tac
    let w := short (thin 10 0x15b001a6c80e460032a5204dd400d38201a75402b032069d7800c4d801)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11695 : ℕ := Short.expand stream stride rawCell13323
noncomputable def rawCell13324 : ℕ := by
  run_tac
    let w := short (thin 10 0x15fc01c1100e7fa03306004cc2a5d14b4ba30f96a9512e8aae50aa5ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11696 : ℕ := Short.expand stream stride rawCell13324
noncomputable def rawCell13325 : ℕ := by
  run_tac
    let w := short (thin 10 0x20c001987cae2ab972a972cd25dad0d235a3d26aa848d69151a0ba6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11697 : ℕ := Short.expand stream stride rawCell13325
noncomputable def rawCell13326 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fe80194b4ae4a89725572cd1b1ad1f635a1a46aae52d69091a0a2a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11698 : ℕ := Short.expand stream stride rawCell13326
noncomputable def rawCell13327 : ℕ := by
  run_tac
    let w := short (thin 28 0x56c0109b20153b00e230009529024e660560b00543400f7ab030e08035d500d44480773900aeec00a0640b3af00d89b01a8f52e08aa5b9544af3b39524632cd1e659a104bb2619669572d176652a064a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11699 : ℕ := Short.expand stream stride rawCell13327
noncomputable def rawCell13328 : ℕ := by
  run_tac
    let w := short (thin 28 0x57f0110440160b00e3fd0098300244f0555950a511994f9e797052d2b4c3e5d0f214776e94b41b2892a25b155cad54b95ae68d611b1aba4bb4f3ec692348d4cf49a9ac835b43b6a6b72d51ca5a2a12341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11700 : ℕ := Short.expand stream stride rawCell13328
noncomputable def rawCell13329 : ℕ := by
  run_tac
    let w := short (thin 40 0x7d96104402a0b00c3fd017830014a4451c9e0a92fe15d61d286ca854995ca4b1e1527eb9706152b5b7e5cbfc4a22332bd3cf2bca5a5b187cb01e4286edd2b68365c2544a82ab95aa972f5cd1a315bb432cc68c8d8d4925dab9d6b492d36b674cd08691a11e934b590682876d0d6e5a5b94b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11701 : ℕ := Short.expand stream stride rawCell13329
noncomputable def rawCell13330 : ℕ := by
  run_tac
    let w := short (thin 10 0x20b001cf3cae76e97341b2cd545ad21535a47e6aab20d690eda0adcb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11702 : ℕ := Short.expand stream stride rawCell13330
noncomputable def rawCell13331 : ℕ := by
  run_tac
    let w := short (thin 35 0xafe00a0980e41100482c036ff405a0c006a91155278294bf8529950aabf5cb86df94aff12888cca9cf3ca929697061f2c4790aa3b74a2a0d958951298aae55aa5cab73468eaa2d60eb5ad969b533a66a8854d611f9a89f634e1a46967a4d2d641ae21db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11703 : ℕ := Short.expand stream stride rawCell13331
noncomputable def rawCell13332 : ℕ := by
  run_tac
    let w := short (thin 10 0x20880191994e29697261f2cd075ad2bab5a5796aa7d8d68691a09e9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11704 : ℕ := Short.expand stream stride rawCell13332
noncomputable def rawCell13333 : ℕ := by
  run_tac
    let w := short (thin 10 0x209801bf5cae6df972ff12cce85ad15bb5a2cc6aa75ad68b4da09d3341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11705 : ℕ := Short.expand stream stride rawCell13333
noncomputable def rawCell13334 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f651b0e94e6572b2c7854e5d9ad4aeb5a9966ab486d6a67da0d38b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11706 : ℕ := Short.expand stream stride rawCell13334
noncomputable def rawCell13335 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f4801952cae49e9725792cce41ad1aab5a1066aabe2d68d51a09bcb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11707 : ℕ := Short.expand stream stride rawCell13335
noncomputable def rawCell13336 : ℕ := by
  run_tac
    let w := short (thin 28 0x592010fba0164980e3e9009801024356554e54a502f14f98d97054b2b4ac25d0f49479b794b35d28927a5b15e4ad49f95acf0d60e41ab9f4b4f35569220cd4cda1a9a7b35b3c06a6a64d517c5a29aa341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11708 : ℕ := Short.expand stream stride rawCell13336
noncomputable def rawCell13337 : ℕ := by
  run_tac
    let w := short (thin 40 0xa72020fba02a4980c3e90178010148a051c6aca91e095d2ef28672a548b94a496c1527d897074d2b5fca5cc0bca205e2bd31b2bca965b1584b01e928736f2b66ba5c24f4a82bc95a93f2f59e1a3134b4325c68c720d48fa5ab9a1b492766b6670d08419a11b434b4f6682780d0d4c9a5af8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11709 : ℕ := Short.expand stream stride rawCell13337
noncomputable def rawCell13338 : ℕ := by
  run_tac
    let w := short (thin 10 0x249801cc6cae9b797335d2cd2f9ad1e135a3b56aa9ecd68f01a0a99341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11710 : ℕ := Short.expand stream stride rawCell13338
noncomputable def rawCell13339 : ℕ := by
  run_tac
    let w := short (thin 35 0xb2400a4fc0e3ee804926036fa405a00406a281551ab294782528e54aabec4b87f294b02f288178a9cc6ca92a59705612c47a4aa4dbca29ae95893d298af255a4fcab67868e97cd60d0dad93b3533386a8784d60ed5a89aab4e1066966d0d2d3d9ae1e0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11711 : ℕ := Short.expand stream stride rawCell13339
noncomputable def rawCell13340 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f740182f14e2a59725612cce01ad26935a5046aa6aad68419a09b4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11712 : ℕ := Short.expand stream stride rawCell13340
noncomputable def rawCell13341 : ℕ := by
  run_tac
    let w := short (thin 10 0x24fc01bec4ae7f297302f2ccbc5ad134b5a25c6aa686d689d9a099c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11713 : ℕ := Short.expand stream stride rawCell13341
noncomputable def rawCell13342 : ℕ := by
  run_tac
    let w := short (thin 10 0x29c80197794e2e52b25b054d5b1ad2ca35a5846aac48d69639a0b07341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11714 : ℕ := Short.expand stream stride rawCell13342
noncomputable def rawCell13343 : ℕ := by
  run_tac
    let w := short (thin 10 0x8a51af414e6152b2c2654e189ad44635a87f6ab278d6a1b9a0ca0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11715 : ℕ := Short.expand stream stride rawCell13343
noncomputable def rawCell13344 : ℕ := by
  run_tac
    let w := short (thin 10 0x169c01b8f00e733032ed204cb965d107cba20a96a7212e883a509c3ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11716 : ℕ := Short.expand stream stride rawCell13344
noncomputable def rawCell13345 : ℕ := by
  run_tac
    let w := short (thin 10 0x1da4019054ae20e97270f2ccc69ad00135a2c06aa4fcd689bda0ab7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11717 : ℕ := Short.expand stream stride rawCell13345
noncomputable def rawCell13346 : ℕ := by
  run_tac
    let w := short (thin 28 0x5a7010e3c01629c0e39980976902486e554d90a505114f95f97041f2b482a5d0fa9478e394b25d288e425b1074ad38795aad0d60a7dab98d34f253692004d4cb01a9a0435b2fe6a681cd5126da293f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11718 : ℕ := Short.expand stream stride rawCell13346
noncomputable def rawCell13347 : ℕ := by
  run_tac
    let w := short (thin 40 0xa35020e3c02a29c0c39981776901479851d0dca919715d2462866c85489e0a49381526ec9705cb2b5c225cb824a20a22bd2bf2bc83e5b1054b01f52871c72b64ba5c1c84a820e95a70f2f55a1a305a3430ba68c53ed48c69ab8f6b490c66b63bcd08009a116034b4086825fcd0d039a5a4db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11719 : ℕ := Short.expand stream stride rawCell13347
noncomputable def rawCell13348 : ℕ := by
  run_tac
    let w := short (thin 10 0x229c01cafcae8e397325d2ccfd9ad18735a30d6aa810d68bf9a0a07341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11720 : ℕ := Short.expand stream stride rawCell13348
noncomputable def rawCell13349 : ℕ := by
  run_tac
    let w := short (thin 35 0xb4e00a2e00e38f0048a7036e66059da4069e615543729465c528d90aab764b870894ae09288288a9cafca920f9704152c47d4aa471ca292e95872129883a559c3cab56868e7ecd607b5ad8633531de6a861cd60c35a8929b4e002696580d2d021ae17f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11721 : ℕ := Short.expand stream stride rawCell13349
noncomputable def rawCell13350 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c780185114e20f9724152ccaf9ad1deb5a3ce6aa4a6d68009a0960341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11722 : ℕ := Short.expand stream stride rawCell13350
noncomputable def rawCell13351 : ℕ := by
  run_tac
    let w := short (thin 10 0x28d40192314e2782b24e054d119ad24235a48c6aaa66d6922da0a91341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11723 : ℕ := Short.expand stream stride rawCell13351
noncomputable def rawCell13352 : ℕ := by
  run_tac
    let w := short (thin 10 0x28f8018af94e1ab2b23d054cf5dad20035a3ed6aa8dad69049a0a53b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11724 : ℕ := Short.expand stream stride rawCell13352
noncomputable def rawCell13353 : ℕ := by
  run_tac
    let w := short (thin 10 0x1aa801c4300e89d03318004d5ee5d202cba41196ac852e910a50b224a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11725 : ℕ := Short.expand stream stride rawCell13353
noncomputable def rawCell13354 : ℕ := by
  run_tac
    let w := short (thin 10 0x230001a08cae442972c892cd3d1ad0b135a4336aa722d68df9a0ba2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11726 : ℕ := Short.expand stream stride rawCell13354
noncomputable def rawCell13355 : ℕ := by
  run_tac
    let w := short (thin 28 0x6aa01110c0167cc0e44e8098c00247985558e0a51b814f1f42b080b2b50465d27114718b28a3e650990a5b2214ad64495af1cd60ea1aba7a34f38e6922c4d4d0cda9ad5b5b4b16a6b9cd518f9a29c8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11727 : ℕ := Short.expand stream stride rawCell13355
noncomputable def rawCell13356 : ℕ := by
  run_tac
    let w := short (thin 40 0x57f0209b20293b00c23001752901513a01dccc0941301d822007058049fe804c1801273a030ea0035c040cbad80286803cf5603dc100b3aa010889006e72035dd80c40c80875e01b1360751ea530e54a322f94c4552c8aa25b9a0ca920497680f2888c65123ccab4209424c328d2ae55aecca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11728 : ℕ := Short.expand stream stride rawCell13356
noncomputable def rawCell13357 : ℕ := by
  run_tac
    let w := short (thin 40 0x596110c02a7cc0c44e8178c0014f1051cf30a932315d51d286c70549488a4a98152a4c970af72b696a5cd324a23702bc3e853d0165b208cb04e22863165347ccac3214a844295ac892f5e39a315ab432ce68c750d493d1ab9cd3492f46b6768d08589a1219b4b5ab682962d0d739a5b1f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11729 : ℕ := Short.expand stream stride rawCell13357
noncomputable def rawCell13358 : ℕ := by
  run_tac
    let w := short (thin 10 0x27cc018fa14e18b2b23e654d655ad26235a4b26aab56d692c5a0ae7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11730 : ℕ := Short.expand stream stride rawCell13358
noncomputable def rawCell13359 : ℕ := by
  run_tac
    let w := short (thin 35 0xad80093cc0e26c8044ec0368c00594a406c4e81573301504c02a0b00ab9d01870100aeb600a1a009bd5809704030ea80462240a39c802776019032019d7805c4d80b47a94e8ed2e0d065d9024b34079684792e0ae6589d9cae2319568f32ad0825e130ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11731 : ℕ := Short.expand stream stride rawCell13359
noncomputable def rawCell13360 : ℕ := by
  run_tac
    let w := short (thin 35 0xd5400a7f80e4430049f303713a05a30006bc41553cc294c8c5298e0aad264b8a5a94b4c9288dc0a98fa1494059708232c5388aa0c59421f3298c8529910a55b224ab78e68eb2ad60e69ad97a3533b46a8988d612c9a89c734e162696866d2d6adae258b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11732 : ℕ := Short.expand stream stride rawCell13360
noncomputable def rawCell13361 : ℕ := by
  run_tac
    let w := short (thin 10 0x2218019b814e4059728232cd1c5ad2d9b5a5e06aa71cd68589a0a19b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11733 : ℕ := Short.expand stream stride rawCell13361
noncomputable def rawCell13362 : ℕ := by
  run_tac
    let w := short (thin 10 0x1651a8e94e5222b2a6054d9d1ad335b5a67c6aae28d69a79a0b7ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11734 : ℕ := Short.expand stream stride rawCell13362
noncomputable def rawCell13363 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b2001a5d94e4502b298e54d5d9ad2be35a5ae6aac5ad69691a0b14b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11735 : ℕ := Short.expand stream stride rawCell13363
noncomputable def rawCell13364 : ℕ := by
  run_tac
    let w := short (thin 10 0x26d001828cae0789720df2cd964ad21215a2bd2aaf6e569384a0b52941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11736 : ℕ := Short.expand stream stride rawCell13364
noncomputable def rawCell13365 : ℕ := by
  run_tac
    let w := short (thin 10 0x1be5195e94e4e12b2d4a54c2de0d44835aa806aa3fb06892200a2e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11737 : ℕ := Short.expand stream stride rawCell13365
noncomputable def rawCell13366 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e251a1214e7b72b29c254c8e20d068c1a8906aab690687f600924401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11738 : ℕ := Short.expand stream stride rawCell13366
noncomputable def rawCell13367 : ℕ := by
  run_tac
    let w := short (thin 28 0x9b40100a32942425e03c4a906f9642c8554fe1050aaa0fa7a2b0848534af4ad2fd20712b40b582509edcab27094d6a529ab030608e20b85bc0f0d1813120d4ea01a999d41b1898262ed0516d2028fec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11739 : ℕ := Short.expand stream stride rawCell13367
noncomputable def rawCell13368 : ℕ := by
  run_tac
    let w := short (thin 40 0xaa9600a32a82425c03c4b706f9550b529c590a9203a1da352867f084836904d27152abb2b0cb25344550cd3c14215543d4f453d090ab15e9505fa406256836b04ac3db9484e129ad4a575606030bbc0301280c4710482de0b9a8c091c98363bb00a241a154034b33a80231300c5da05ada401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11740 : ℕ := Short.expand stream stride rawCell13368
noncomputable def rawCell13369 : ℕ := by
  run_tac
    let w := short (thin 10 0x24251d3d14e12b43358254c8960d0b3c1a04a82a675068626008bb401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11741 : ℕ := Short.expand stream stride rawCell13369
noncomputable def rawCell13370 : ℕ := by
  run_tac
    let w := short (thin 28 0x52950431294a065e0484a91f996415685604505427a0f80f4314f45359c50d4b02075fa40b34e8084ad0b56094d73641afd10608960bd2fc0f16781209504e49e098d08bb18a1662fc2d0cea028c4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11742 : ℕ := Short.expand stream stride rawCell13370
noncomputable def rawCell13371 : ℕ := by
  run_tac
    let w := short (thin 40 0x22c9604312a8a065c0484b71f99552c651c2ad09333a1d70a407022848fe104b8d212614430e22835964acb0ca0284f43d01e83e9e8ab338a10960406bf483669d0c095a08ac129ae6c875fa20353634369a80c44b04a97e0b91c4090b78371a500812a01493c0b1a114231428c5f85599d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11743 : ℕ := Short.expand stream stride rawCell13371
noncomputable def rawCell13372 : ℕ := by
  run_tac
    let w := short (thin 10 0xa0651c07a0e5fa43334e84c40c5d0608ba1cd16a3422e8628508bf0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11744 : ℕ := Short.expand stream stride rawCell13372
noncomputable def rawCell13373 : ℕ := by
  run_tac
    let w := short (thin 35 0xa528877a5e10c4a42819761212d87e656cb19550ab414cce82a0450ab0a21865928ac3280a13d09c07a09a7a2b0ce28465810a2fd2029a741825681ab04a5b9b20b7e880e2062e08e20d85bc138d28281822e0734588b3c0e04a81724f02c6845e0c50a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11745 : ℕ := Short.expand stream stride rawCell13373
noncomputable def rawCell13374 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 13041)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11746 : ℕ := Short.expand stream stride rawCell13374
noncomputable def rawCell13375 : ℕ := by
  run_tac
    let w := short (thin 10 0x132519374ae0519723d12cd8510d0aaa1a72e42a848568af4a0bada01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11747 : ℕ := Short.expand stream stride rawCell13375
noncomputable def rawCell13376 : ℕ := by
  run_tac
    let w := short (thin 10 0x7a251b9720e2bd2b2eb684da6a0d0c1c1aa8182b120d6aa01a0d3ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11748 : ℕ := Short.expand stream stride rawCell13376
noncomputable def rawCell13377 : ℕ := by
  run_tac
    let w := short (thin 10 0x146518aaa0e4242b257a54e9b1ad18341a18382a1a306a241a0d40341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11749 : ℕ := Short.expand stream stride rawCell13377
noncomputable def rawCell13378 : ℕ := by
  run_tac
    let w := short (thin 28 0x4c9504dd2948625e028ca91e89652552d5c29054a9a0f84f4302aa835cb90d407a07a7a28ace2809090ab15e94d75b41b53b0629b1abb4d40f30681230704ea06098b3c1b04a82724f05034602c48341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11750 : ℕ := Short.expand stream stride rawCell13378
noncomputable def rawCell13379 : ℕ := by
  run_tac
    let w := short (thin 40 0x2309604dd2a88625c028cb71e8954b3529e4aa5938121d828406e1484a8d4a4b47212792430c28836aecacaf720295343d09e83c5550b39721080f4074f45359c50c2121482bd29aeb6876a76034c940397380d4d8d49a6a0b8bbc0901283703900860e01540c0b16780209500e49e05868c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11751 : ℕ := Short.expand stream stride rawCell13379
noncomputable def rawCell13380 : ℕ := by
  run_tac
    let w := short (thin 10 0x86251c27a0ea7a2b2ce284e9720d558c1aac082a2cf06812a00c93c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11752 : ℕ := Short.expand stream stride rawCell13380
noncomputable def rawCell13381 : ℕ := by
  run_tac
    let w := short (thin 35 0x9928871a5e1374a42189760a32d87a256acd4b592a954e04829c290abc9218abb28abdc80a54d09c27a09155430e5c84603d0a53d142671418848518af4a5bada0ba9d80f4b90605de0d80941381c829563062b020898340e18381750302c59e0e025401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11753 : ℕ := Short.expand stream stride rawCell13381
noncomputable def rawCell13382 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 13076)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11754 : ℕ := Short.expand stream stride rawCell13382
noncomputable def rawCell13383 : ℕ := by
  run_tac
    let w := short (thin 10 0x23e51d5d94e1154334f054c53a0d0bbc1a01282a6a3068726008eec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11755 : ℕ := Short.expand stream stride rawCell13383
noncomputable def rawCell13384 : ℕ := by
  run_tac
    let w := short (thin 10 0x28651866a0e00243219e84c0460d523b5aa5d6aa08d06aa1da0831c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11756 : ℕ := Short.expand stream stride rawCell13384
noncomputable def rawCell13385 : ℕ := by
  run_tac
    let w := short (thin 10 0x273801acd4ae85a972be92cca05ad03f35a9d1d6a67ed683cda088a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11757 : ℕ := Short.expand stream stride rawCell13385
noncomputable def rawCell13386 : ℕ := by
  run_tac
    let w := short (thin 10 0x25251d2d14e9402b349e54e1c5ad423b5a81b6ab126d6a00da0c52b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11758 : ℕ := Short.expand stream stride rawCell13386
noncomputable def rawCell13387 : ℕ := by
  run_tac
    let w := short (thin 10 0x15251a2294e46b2b28ac54c6c5ad0efb5a1d36aa43ad687eda0909b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11759 : ℕ := Short.expand stream stride rawCell13387
noncomputable def rawCell13388 : ℕ := by
  run_tac
    let w := short (thin 10 0x20251be614e7ed2b306c54cfb9ad20e35a4016aa89ed690b9a0a37b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t11760 : ℕ := Short.expand stream stride rawCell13388
private noncomputable def subtotal1628Part0Bits : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let value ← proposedRow fetch [(0x3000000000000000000000000000000000000000000000,22), (0x400f002600037844ce058000f00004b4000001b04c004800000014e800f,24), (0x303030a0361c6867242ff11427f830480090000000000b800e001490949504400a82200001c05400,25), (0x8e6eda3bcd632400028b1122eda000000000000000000026c51a1e8caaaae0b74e5ae9e83cd55d81,26), (0x1e116ae2caee66dcabcf740c5f27b20be0956,27), (0x17000700000e002e001400000000027e00220040d500017b80000000000000,28), (0xc22f637891714dc00000000000000000000000000000000000000000000000000000000000000000,29), (0xb611e91f701ee1216084bef71d377626cb5718d89f4083f9f944538135c29886671a787c545dc9f8,30), (0x582a15d782c10bd09d66dfb94c1200,31), (0x4001005c0038000000000000a0000000000000000000000000000000014000000000000000000000,32), (0x6800f00000000000033a83e20400002012003c000280300000e800200000000000008001400,33), (0x2c006032001c00002230000c0680010000d03400001b07400180006826003000c000b5800090217,34), (0x54400980000000000003f64d3f02c0001c078001004004b81700000800005000004c0800120e0011,35), (0x1ed77581d0036ee6a52b6440502c535760c83a0,36), (0xf332c3be8f0112b24a29f23c0f022038000000000016700017be287e000000000002c00023428c17,37), (0x90693382420680200007041e79aaa6d6254c976c126a2e5ef9210d6ae42ea6cb5a48a2ca8e85e9d1,38), (0xe342005317639e3549e5c6b99c5cf05846a38017eb3825477430b80762106e8007e5e64213ea0220,39), (0x1d272cc8bcc9b715b5afa3627d5432687dcb2b063c5c7540147e3a8e4303d7350087c6dd8ebc5e7e,40), (0x621983483b4cb82f4cfa859ca875c8106a2d96c7d34ecb615e6e7b83d9cae61a6bae331c225741d0,41), (0xe594ea037ac8c5726c14aeb244e3a9a278cd2dd43448ace0298d4c31ceaee359c2467e1522750269,42), (0x4eb65c6009509db511623ef4c6687398472a840e1a74c398600526a001233eb5b24c00e80195202c,43), (0x110af0a2ac5ea76e0bdd91b3019a2b21e24c4f5990ce47582e73f0a2070d40deb12,44), (0x900000000000000000000000000000000000000000000000000000000000000000,57), (0xf000000380041200754065f075a492d801200397001800192004bc9bc3d758000000000000000000,58), (0xb7360880a97c280d80ce1a2fd58191a6e0900983de7187ebc2987d72d5a018000000000024000000,59), (0xd81e0a02e001800600090019c86dd6d98b225ba12000b8381c2ed9c2d0e0008000480088006003a0,60), (0x220c8000503a0181764cc040340007400d801500273b8320580010026002400064160014068000,61), (0x4832000000cd020030000300000000000000000002819027baf040405800780050001e8ad80b8009,62), (0x3014003a0,63), (0x40000000000001100000040150380000000018ef280b100000,64), (0xc0220000000000000000e80f6068000000000000000000000002800064110241c000000000000000,65), (0x78060b0000000000000000000000000000f0340000000000000000000000000000000000000,66), (0x8180340000000000000001804414000000000000014000a008120000000000000000,67), (0xa81600000000000000000000000000000000024000000,68), (0x3a00000001817041c0303a80300c000000000000000000000241704000000000000000000,69), (0xb078190000000000000180000000280180e0000000000000000001203034000160,70), (0x5810098200601a0002e0001600000000000,71), (0xe7480000000000098000000000000000000000000000000360000080000000000000000000000000,72), (0x2800000000c180000000000000000000000000000000000000000000000000000000051a1,73), (0x70062000000000000000000000000000000181e054000000000000000000001e0000000000,74), (0xb80000000000000000000000000000000000000000000000000000000300000d60000000000,75), (0x480000000000000000000000f0000000000000000000000000000000080000000000006000000000,76), (0x4c0004960000000000000000000000000000000000000012000000000000000000000000160000c,77), (0x1c0000000000000000076d9e1ee11b1ed6518debc2a51d3e500000000000000000000000000000,78), (0x173575f600100c8000000000000000000000000001e00720,79), (0x160b0000000000000000000000000000000010003a0d80005800000000,80), (0x18150000000000000000000000000482a00001100000000000000000000003a003001,81), (0x3307926e58160001c00000000000000000501700000000000000000000078120000000000,82), (0x16090000000000000000000000005281c0000400000002a00000000000000000000000000,83), (0x640900000000000000000000000002c411000150000000000000000000000000,84), (0x5822000000000000000000000c02e00000070000,85), (0xb800000360000000000000000000000000000000102000000000000000000000000000,91), (0x24000000000000000004804000000000000000000000000c05000000000000000000,92), (0x320000000028020000,93), (0xb8380d00c0482a00000000000000000000000000000000000080060000005800000000,94), (0x401900000018000000000000000000000000000000830000050080880000480000000,95), (0x1e384975ae8406000000000000000000,96), (0x351028004800000017000000001600000000130000a0000000000e00000000000000,97), (0x680020000000000000000000000000000000000102200180000000000000001e183800640000000,98), (0xb83750003600000000000000018000000000000000000000000001528000000000000e,99), (0x971c00700000000000000000000000000000001b068008000000000,100), (0x180000000000000000000000c006003400000000000000000000000000000000000000000000000,101), (0x101940240000000000000681e002600000000000000200000098000000000000020060,102), (0x1504f4458013aaac222126cd1e75cef526bd182955580120000000000,103), (0x181b8a78000000053c00000000000000000000000001403800000000000000000000000000005c00,104), (0xb02009100000000000000000000000d818067b0000000000000000000000,105), (0x1658000000148000000000000007016005000000000000000000000e0b009e,106), (0x300000000000000000780000000000000000c0000000000000000000000000000000,109), (0x1600000000000001400000000000000e00000000000000e0000000000000004800000000,110), (0xb000000000001e0b808000000003001806000000001a0f004000000e000000080000000000000000,111), (0x8000000000140000000000600000000360480000000018360700000000058280d00000000070280,112), (0x4c1200000000040340400000000040000000000000000000e00000000000280c050000000003c00,113), (0x541c00000000000000000060203200000000000a81a0d000000000000000001d0001d0000000012,114), (0x3013000000000a0281a0000000002008050000000000c83400400000000001e0000600000000018,115), (0x4c00000000036058020000000000000000081a0c00000000005c1005c000000004c00010000001a,116), (0x3400000000360f000000000c0360d000000000481204000000000282c0018000000004410,117), (0x302c05070000000d0781806400000000141d030000000001410060000000003412001a0,118), (0xf02609010000000000000000000000000110301b000000480307810,119), (0xc5a44acc13906100000000000000000000000000000000000000000000000000000000000000000,128), (0x2b19cb7646a88e00529ef019a0532cdd395d819c29f34e8a958d90617588b2dd55ca30845e14820c,129), (0x9362b9aa11b9eee88b46943b37e86171e2e9a636cb93cbe3451268de01035952a71fb14f4cae6257,130), (0x1ddb28648b76fbb786c165c1dcc0e2430d9e6463ab5cc1f0c11b4b127b74129f292c9937b045efc0,131), (0xc90000001a9e8d7eb154356280d96056acec34e56a006917132a565c63564c96079ec5cec10899f9,132), (0x80000000000000000000000000000a2c0000123f1263a1ed07e3254f8c688000047c0001ecec406,133), (0x709b309df5e8afb9bf80080e003c93a6820000000000001800000000000000000000000480002000,134), (0xf434d2446700e299acd3e901b5f2b513999cf776e4a425a2578ec9a525943475d84398b3a36b1ddc,135), (0x5ebb0a4470b1cefc647152618add9be2a6225d4b318fc5f76953a2c0766b2ac1b96eb26149a73ea4,136), (0xc5ea47785222f85c09f7500b51cbdeb6a55d9aa098c50571161f49d61a8cbad4939af7d7078914e8,137), (0x2eedec2f95dc1324270fa134639ee5dbfb6cd9115bc6fc950b76a4bd84f7f2a99276ddf334fe3e05,138), (0x4ef694b345ce904ea517b9e17ab90528bce1f74048121325a113bce3f306a32a5c2a08b35d9547e,139), (0xf5b2e8949bb04b57c91e769a0e49ab91770c3d40856e17234bd66e7b3ea082cd3054cea18b781a0c,140), (0xddc63d10b37f1dd15da71cba0cf940242c28031e7aaf745e28305ca5b92f3c0fc7624ec1a8924ddd,141), (0x6ad91bd49deba7439c5908f2b97aafb040d30d29bd0e41b89a091b9f6ce261f33f729cebe9954f83,142), (0xb48b05b972128422198659267d42edb4d0eaab71ef23323a67d9975b9c78e2a4359bcdb944312845,143), (0x77758d227da04a814e334f3a893e80a5576414a3279b06716407343a8c607f5072fafe782d6f1d51,144), (0x7993a1198aaa49e279fe608da94603bef2961ca3c9128948d01922ddea6e997765dc1ce3d8b0a113,145), (0x2c1742017d943408542ce5d85ddb651c4e7b84678b7c6e8fa9b7a073783595018e23082bb6cbae12,146), (0x341f72ca22c4f99c3576be1c9ae223c00b4699f9206059da32881d3a5271637c9d4134ad8283b834,147), (0xaf603ef88791f6d0268ada1943e9646267b6350738da07b5d45b666d251557b9843f845fad8f5573,148), (0x92803051141b85046a480e67619b16eb57589f21adf88c8f229002767033e09c3d165268aeac83a9,149), (0x49a3e1d2b1a8176a673ecbc291b61e9f663ce9cb323a21da1cd6da54de737e31ae964e82d22439c1,150), (0x900203af8741756018823ec764e2b9cc1245bd9c9e36a4105e49b3cf7760506a74519852dcd3,151), (0x70c007555e440219ae02163336f9c3a303acdd55057961852e412a674804705df2b13ceafdcf1be,152), (0x4975971d8d6dc1703b95e5877ea64dddf9b0c17cdf9f0f5bab1eab94963b526b95cd608c3d69d0ad,153), (0x92274b4d4daa2b67094f1dd8781f6b965b6e888bb7c17bd140ee7d58323afb9866e629ce18cceef,154), (0xa767748d156513e69bc34dba234e74ea3ddc2e3e8123a20828a7740eedcb4b2ebe795dbe645f3379,155), (0xf6050b12e0ca7a8b8a8f58da0c3306878f34476d826cadabb7f34946e4624bc8bb40aa51552b615a,156), (0x8671ae4cae2f9e412cb1d588f230d992f6a343016e2218b0ce480cb07661da8b72c38b719a418ee8,157), (0x16f92c6a7a136e8f6ac1aa1222ce9d16536555ccb3a867efc13761aa1b101e64a6a213067ae319cb,158), (0x90b7485b620e783ce90635938cf6028c068c99f539a08e183255455c9d2728c6e5a2acadbb90548c,159), (0xdf45ca0dabed6731247c50e4cf5e1a5748775d18503262ba78a739b2eaba14f40ea429b485a7c3d0,160), (0xbfa38b2b318a98cd830ca62ec6f6a264b9c5d79589cf55cccb8ed717caa77000fb010c04d63b3ea1,161), (0x63d51aa5d33a56b4e8f56ae2f30dac1c072a44f36a88fa4eb43b167702a8eaa94503c5f22006ac6a,162), (0x50d6c1c6235d96f0c90494e08c79bd54089a79d61e1672d1ea2a2c4e3823cb5cdeeefeda98eb6afd,163), (0x4e3a2124b724ccba8834a2de51b548309a4bcd426dd583341036a943a4587213b5ade861c49995a5,164), (0x383686917ed604b88937dc107d93b04c0759a8bef5c1e54a15b01539818302aa5a8ed581e4aeaa21,165), (0x36ba68cea9574507eb283f5f62de6de69d5cf7b9133d4f000588a59f7ac228196756cba32e354d2d,166), (0x52dccde93748dcd72b0cd1c4576c79ad9116971c1cb5c67502d7a05189eaa8514df0449b9c6f282e,167), (0xbd07904823992f4eb8111e04b809910a141f58de28490ca81e650a4c65687e463adecb046c089e28,168), (0x188118cc2d8f4611687b963d253811210f80e5b47ad1e002cf6a0bdd107132b9bc36058f9f607040,169), (0x44aaf52449400724d393bf766592df13aed85e1fe,170), (0xd8c00000000000000d71028000000000000000000000000000000000000000000000000000000000,176), (0x4115982dc1939c3f4691b2b1b46a9b8bfbcd19a2d8e89b62e306fd3000568d699c775e0746048f60,177), (0x6d4f95b0e6b70af250aa7ca088d83a141743862a7e4cf478871a82dc6592eca4601c3797106db433,178), (0xd5248173a6b1f44aa1fcd878a228391f0387e94f0ed030b8e86c302e72ce0e7d398c9b76b0ce0306,179)]
    let z := closedResidue value
    unless openResidue z == value do throwError "inexact packing"
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit z)
private noncomputable def subtotal1628Part0Short : ℕ := openResidue subtotal1628Part0Bits
private noncomputable def subtotal1628Part1Bits : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let value ← proposedRow fetch [(0x94c5002ae9920979a0dd61b562532b64e05f5387784c3e86fa1e1e676d829533d540aa3dee9e6ce1,180), (0x1a1ccb511ab47be106052039e36acb4004d9798ac6990625a366e2ba5a956722ef6e6ee7067c0d1e,181), (0x4d2da3d2dd0d47e22630315dcd4eb1dc671105e8e5bb1688421c486cd1b1cbc7b28bde837c5c44b3,182), (0x10b944da2ce21674e13004a130571cbf466f79cc29eb413d55d9d4aa8da456c6220a7778ada99d54,183), (0x81c6b436cf9709768537352084280282d88f4609c2546200c18c1350c2424eee170d5add38590aab,184), (0x7c2d3f156a754f546362c6621ceac578e2b01a1a46dd0583639d64499d2d5866c3e02a1652219800,185), (0x668de1da52e05e6e5c886e531a5e334e10b7a8503575c54667dde8528f60c4ca2d5c01f38f4a2451,186), (0xbe20b5e8d7a6f9d42f852ac790d7529066d69f9df547dbdc00306b553e7d76ae618f7993e88a6670,187), (0x78b49e7447692a95c2e145471ae719e5bc6349e6c5f6f28e0894a9457714b87e63f59c974b874a9,188), (0x313b396a2f74e35d9289d37b3a529ca5d132743219db946ef81d8ab485de83f909cf3d40c5b98d08,189), (0x6e9279c4573b14a1b0f7d9ade8d46a2043794eebf75288039e91a51ee685702cccb20ab2ab8c1074,190), (0xc3a8bd583dd1961e49b800a454cf077f2fe6ac9419778d461c989db10c7e48b29f5898130f5dc5fb,191), (0x4e4cf18144a17963d14738ea30f9170ac10de1afde9f1a2a9882df696d2cd9537dcc46d2e9ab5193,192), (0x7801800046ddc13cb4181ade18cec105c0c0080c07058f42c0580e0c946d782e0a0220001a0c1e00,193), (0x6004f05ddb6702a0296ee65acb032423944f1a40ece71a82240240e7bc4326c0e033429b0100100f,194), (0x4d70888e1be65ac598f89592cde37d0705345a17480ad00000885830014003b20001ed82c37d5abe,195), (0xd44f5af1b025e271dbd2e19276a3a880d2b32959deca6f4ea3924c6556d17522ce0f4214a29c855c,196), (0x857586ece6762ee0a0c29f0b0ba60bb57782cf81318fe9e89841f4f0bf22b566ac87a771a2b6396b,197), (0x90a5d615aebe2d140fce71e0a5648332f376dcdc43ef99ec2869fbb843831125a6d96646ba9961e9,198), (0x1f499f222d2ca638591b2aa0644388d567496717ec979b3b930fbd0bc9e23be66b4994bafa6beda6,199), (0x38588a4cb0f1ba1bdb4e8c861e4cf45d4322ba0e574815f97bcf2b56a05af6eca9e768c050d49c62,200), (0x180009a3cae4508ccd964eaa11bbb98a708b3542f6153b4e479f6ba0bb78d7074e5d0a0b01ce9e,201), (0x2001900180036613bed7aeeb3ad015024e0c1c0f0141106d005e01d00404001a00701d0180b04406,202), (0x5719e00a41e817ded40a01f4078282000b63ac17c82e00b00081c00f6c00500c09f0f4702c020300,203), (0xb8011da4fc5c006bef2de001e0020005e60002a0002dd00040003409820106808800040008001cc4,204), (0x1e00280098008002eb002a0014004820304c11700110032c7dcc002000d8004978cb7784003c00,205), (0xb4b075edba8028215e12e02366014ba5cbb06afd4b617a012f9133e1dee206ecf7f8c0441140067a,206), (0xf701056f2179c9cb3925d13273582a9181a9b77a4c403e4e021409c56000c3ba5b00591592d33c02,207), (0x23c6b85730f7c0cf50600ec0328097ac3a5e9a0b8f4367705b136fe444e00ae007491a4c7204590,208)]
    let z := closedResidue value
    unless openResidue z == value do throwError "inexact packing"
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit z)
private noncomputable def subtotal1628Part1Short : ℕ := openResidue subtotal1628Part1Bits
noncomputable def rawCell13389 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let remainder ← proposedRow fetch [(0x3ea1e74a5457ee2c,209)]
    let mut z := remainder
    for name in [``subtotal1628Part0Bits, ``subtotal1628Part1Bits] do
      let some e := (← Lean.withoutExporting (Lean.getConstInfo name)).value? | throwError "missing subtotal"
      let some p := e.consumeMData.rawNatLit? | throwError "expected residue literal"
      z := z + openResidue p
    let w := residueRow (Short.expand stream stride z)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1628 : ℕ := Short.expand stream stride rawCell13389
private noncomputable def wireM105R21S0 : ℕ × ℕ := ⟨(t11460 + ((t11464 + ((t11452 + (0 <<< 5)) <<< 5)) <<< 5)), (t11646 + ((t11647 + ((t11648 + (0 <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM105R21S0 : Bundle.Follows s 34359738368 wireM105R21S0.1 wireM105R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM105R24S0 : ℕ × ℕ := ⟨(t11460 + ((t11464 + ((t11452 + (0 <<< 5)) <<< 5)) <<< 5)), (t11684 + ((t11685 + ((t11686 + (0 <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM105R24S0 : Bundle.Follows s 1099511627776 wireM105R24S0.1 wireM105R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM105R28S0 : ℕ × ℕ := ⟨(t11413 + ((t11448 + (0 <<< 5)) <<< 5)), (t11746 + ((t11754 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM105R28S0 : Bundle.Follows s 35184372088832 wireM105R28S0.1 wireM105R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q11635 : Good s t11635 := shift hs t11635 105554224611328 0xa310074e50003001a4e0057d7000e0018b600583a0019001ace00585e001300459a0031a5001a004460003202001a0044680032040015004607003333001a00448a0032ea00010045e10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11636 : Good s t11636 := shift hs t11636 105554190008320 0x6650074e500030006860057d7000e0005bc00583a00190006bc00585e00130009470031a5001a00091c003202001a00095c00320400150009dc003333001a0009480032ea0001000a0a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11637 : Good s t11637 := shift hs t11637 105555263750144 0x81e0074e50003000aae0057d7000e000a6b00583a0019000ac100585e00130019060031a5001a0016e8003202001a0016ef0032040015001a7c003333001a00177e0032ea0001001a9b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11638 : Good s t11638 := shift hs t11638 105555263750145 0xac10074e500030016ef0057d7000e00177e00583a0019001a9b00585e00130047be0031a5001a004389003202001a0046ce0032040015004798003333001a0047a10032ea0001004ba10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11639 : Good s t11639 := shift hs t11639 105555263750176 0xa6b0074e500030016e80057d7000e001a7c00583a001900177e00585e00130048250031a5001a0046e3003202001a0043890032040015004b5e003333001a0047980032ea00010047a10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11640 : Good s t11640 := shift hs t11640 105555263751168 0xb310074e50003001e4b0057d7000e001e9b00583a0019001eb400585e00130049470031a5001a004786003202001a00478e003204001500497b003333001a0047db0032ea0001004a090033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11641 : Good s t11641 := shift hs t11641 105555263782912 0xaae0074e500030020c30057d7000e0016e800583a00190016ef00585e00130047330031a5001a00497c003202001a00496500320400150046e3003333001a0043890032ea00010046ce0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11642 : Good s t11642 := shift hs t11642 105555264798720 0xb340074e50003001e760057d7000e001ec300583a0019001eb500585e00130048f30031a5001a00473d003202001a0047760032040015004955003333001a00474f0032ea00010049120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11643 : Good s t11643 := shift hs t11643 105587476004866 0x9690074e500030013710057d7000e0012e200583a001900164700585e0013003f7f0031a5001a003d83003202001a004305003204001500412e003333001a0041030032ea00010047340033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11644 : Good s t11644 := shift hs t11644 105587476005889 0x8a50074e500030012250057d7000e00107e00583a001900133900585e00130041980031a5001a003b07003202001a003fba0032040015003dde003333001a003dc70032ea00010043600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11645 : Good s t11645 := shift hs t11645 105587476070400 0x9cd0074e50003001fa50057d7000e00128900583a001900147900585e00130045890031a5001a004724003202001a00473e00320400150040eb003333001a003da90032ea00010043650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11646 : Good s t11646 := Bundle.recover ready fiveMask_ok wiredM105R21S0 0 (by decide) t11646 q11460 (by decide +kernel) (by decide +kernel)
lemma q11647 : Good s t11647 := Bundle.recover ready fiveMask_ok wiredM105R21S0 5 (by decide) t11647 q11464 (by decide +kernel) (by decide +kernel)
lemma q11648 : Good s t11648 := Bundle.recover ready fiveMask_ok wiredM105R21S0 10 (by decide) t11648 q11452 (by decide +kernel) (by decide +kernel)
lemma q11649 : Good s t11649 := shift hs t11649 105587477053440 0x5d90074e5000300087c0057d7000e00083900583a001900087300585e001300124e0031a5001a000f66003202001a000ffb00320400150011a0003333001a000f760032ea00010012470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11650 : Good s t11650 := shift hs t11650 105587477053441 0x8730074e50003000ffb0057d7000e000f7600583a001900124700585e00130040d80031a5001a003ab8003202001a003f620032040015003d65003333001a003dcd0032ea00010043080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11651 : Good s t11651 := shift hs t11651 105587477053440 0x5d90074e5000800087c0057d700050008650057fa001c00083900583a000900087300585e0012001b0500323f00150011ae003192000a001a61003290000f0011d50031f40018000f66003202000d000ffb003204001a00148c0032a9000700100600321e00050010b000324800020011a00033330016000f760032ea000d0012470033b6000d0043d30016ab0018003e5c0012d800170040d800130d000f003d320017b80009003ab80013d10013003f620017f60013003d640017f4001b003ac20013bb0013003f7f001826001400409000235e0005003d65001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11652 : Good s t11652 := shift hs t11652 105587477053440 0x92a00587b001000087c0057d7000a0008650057fa001800083900583a001700087300585e000a0011d400349f0007001b0500323f0012001c790031ac001d0017ea0031a800030011ae003192001200166b0031cd00090017e30031ba00120012f60031a6001800124e0031a5000d0016db0031db00190017ba0031f90002001a61003290001e0011d50031f4000f000f660032020016000ffb003204001000148c0032a9000300100600321e000d0010b000324800180011a00033330008000f760032ea000d0012470033b6001d0043d30016ab0006003e3f00127c000300402e0012fc0006003e5c0012d800120040d800130d0017004370001a5b000900414d0015e2001b0043c3001a890002003ab80013d10002003f620017f6000b003d640017f40001003ac20013bb0003003f7f001826000b00409000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11653 : Good s t11653 := shift hs t11653 105587477054464 0x8650074e500030011d50057d7000e00100600583a00190010b000585e00130044b10031a5001a003ae0003202001a003c6b0032040015003d64003333001a003ac20032ea0001003f7f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11654 : Good s t11654 := shift hs t11654 105587477053440 0x5d90074e500020009790057e4001c00087c0057d700040008650057fa001b00083900583a001600087300585e000d0011d400349f0015001b0500323f000a001c790031ac000a0011ae00319200150012f60031a600180016db0031db00050017ba0031f90002001a6100329000130011d50031f40009000f660032020018000ffb003204001100148c0032a9001400100600321e00020010b0003248000c0011a00033330006000f760032ea000b0012470033b6000b0043d30016ab00070044b10016fc0018004370001a5b001b00414d0015e200130043c3001a890014003ae000139a0018003c6b0013970011003d320017b8000e003ab80013d1000b003f620017f6000b003d640017f4001c003ac20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11655 : Good s t11655 := shift hs t11655 105587477086208 0x87c0074e50003001a610057d7000e000f6600583a0019000ffb00585e0013003f4d0031a5001a00412c003202001a0040f50032040015003d32003333001a003ab80032ea0001003f620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11656 : Good s t11656 := shift hs t11656 105587478102016 0x9790074e500030012f60057d7000e0016db00583a00190017ba00585e00130045680031a5001a003e3f003202001a00402e0032040015004370003333001a00414d0032ea00010043c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11657 : Good s t11657 := shift hs t11657 105587509559296 0x6b10074e5000300092d0057d7000e00090c00583a001900094100585e00130011ae0031a5001a0010c3003202001a00115d003204001500132e003333001a0010ce0032ea00010014880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11658 : Good s t11658 := shift hs t11658 105587509559297 0x9410074e5000300115d0057d7000e0010ce00583a001900148800585e00130041bf0031a5001a003d9e003202001a004112003204001500416b003333001a0041590032ea000100454a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11659 : Good s t11659 := shift hs t11659 105587509559328 0x90c0074e500030010c30057d7000e00132e00583a00190010ce00585e00130041ae0031a5001a0040e8003202001a003d9e0032040015004550003333001a00416b0032ea00010041590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11660 : Good s t11660 := shift hs t11660 105587509559296 0x6b10074e5000800092d0057d700050009390057fa001c00090c00583a000900094100585e00120020e000323f0015002162003192000a001dd4003290000f001aa10031f400180010c3003202000d00115d003204001a001dee0032a900070016f200321e000500199d003248000200132e00333300160010ce0032ea000d0014880033b6000d00455a0016ab00180041ae0012d800170041bf00130d000f0040e80017b80009003d9e0013d100130041120017f600130043640017f4001b00416e0013bb0013004337001826001400455000235e000500416b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11661 : Good s t11661 := shift hs t11661 105587509559296 0xb5900587b001000092d0057d7000a0009390057fa001800090c00583a001700094100585e000a00180f00349f00070020e000323f00120021550031ac001d0021080031a8000300216200319200120021210031cd000900211b0031ba00120017ea0031a600180011ae0031a5000d00166b0031db00190017e30031f90002001dd4003290001e001aa10031f4000f0010c3003202001600115d0032040010001dee0032a900030016f200321e000d00199d003248001800132e00333300080010ce0032ea000d0014880033b6001d00455a0016ab0006003f2e00127c0003003f340012fc00060041ae0012d800120041bf00130d00170040ec001a5b0009003f8b0015e2001b0040df001a890002003d9e0013d100020041120017f6000b0043640017f4000100416e0013bb0003004337001826000b00455000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11662 : Good s t11662 := shift hs t11662 105587509560320 0x9390074e50003001aa10057d7000e0016f200583a001900199d00585e00130042b90031a5001a004192003202001a00416f0032040015004364003333001a00416e0032ea00010043370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11663 : Good s t11663 := shift hs t11663 105587509559296 0x6b10074e5000200092a0057e4001c00092d0057d700040009390057fa001b00090c00583a001600094100585e000d00180f00349f00150020e000323f000a0021550031ac000a00216200319200150017ea0031a6001800166b0031db00050017e30031f90002001dd40032900013001aa10031f400090010c3003202001800115d0032040011001dee0032a900140016f200321e000200199d003248000c00132e00333300060010ce0032ea000b0014880033b6000b00455a0016ab00070042b90016fc00180040ec001a5b001b003f8b0015e200130040df001a89001400419200139a001800416f00139700110040e80017b8000e003d9e0013d1000b0041120017f6000b0043640017f4001c00416e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11664 : Good s t11664 := shift hs t11664 105587509592064 0x92d0074e50003001dd40057d7000e0010c300583a001900115d00585e00130041370031a5001a00430f003202001a00433100320400150040e8003333001a003d9e0032ea00010041120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11665 : Good s t11665 := shift hs t11665 105587510607872 0x92a0074e500030017ea0057d7000e00166b00583a00190017e300585e001300408d0031a5001a003f2e003202001a003f3400320400150040ec003333001a003f8b0032ea00010040df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11666 : Good s t11666 := shift hs t11666 105588549746689 0x9020074e500030010bf0057d7000e0010c200583a001900136100585e001300409f0031a5001a003ca3003202001a003fe7003204001500405e003333001a0040350032ea00010043d10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11667 : Good s t11667 := shift hs t11667 105588549746720 0x8cb0074e500030010a70057d7000e00133000583a00190010c200585e001300408a0031a5001a003fc5003202001a003ca300320400150043f6003333001a00405e0032ea00010040350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11668 : Good s t11668 := shift hs t11668 105588549746688 0x6b80074e500080008f60057d70005000a320057fa001c0008cb00583a000900090200585e001200201300323f0015001e91003192000a001b44003290000f0019250031f400180010a7003202000d0010bf003204001a001ce40032a900070018c900321e000500194e003248000200133000333300160010c20032ea000d0013610033b6000d0043ec0016ab001800408a0012d8001700409f00130d000f003fc50017b80009003ca30013d10013003fe70017f600130041d20017f4001b0040690013bb00130041b900182600140043f600235e000500405e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11669 : Good s t11669 := shift hs t11669 105588549746688 0xaf300587b00100008f60057d7000a000a320057fa00180008cb00583a001700090200585e000a00174200349f000700201300323f0012001e7e0031ac001d001d250031a80003001e910031920012001d180031cd0009001d7d0031ba00120017140031a6001800123c0031a5000d00169d0031db00190017260031f90002001b44003290001e0019250031f4000f0010a700320200160010bf0032040010001ce40032a900030018c900321e000d00194e003248001800133000333300080010c20032ea000d0013610033b6001d0043ec0016ab0006003e1500127c0003003df40012fc000600408a0012d8001200409f00130d0017003f5d001a5b0009003e000015e2001b003fa0001a890002003ca30013d10002003fe70017f6000b0041d20017f400010040690013bb00030041b9001826000b0043f600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11670 : Good s t11670 := shift hs t11670 105588549747712 0xa320074e500030019250057d7000e0018c900583a001900194e00585e00130041700031a5001a00403a003202001a00407400320400150041d2003333001a0040690032ea00010041b90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11671 : Good s t11671 := shift hs t11671 105588549779456 0x8f60074e50003001b440057d7000e0010a700583a00190010bf00585e00130040100031a5001a00417a003202001a0041510032040015003fc5003333001a003ca30032ea0001003fe70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11672 : Good s t11672 := shift hs t11672 105588550795264 0xa130074e500030017140057d7000e00169d00583a001900172600585e0013003f800031a5001a003e15003202001a003df40032040015003f5d003333001a003e000032ea0001003fa00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11673 : Good s t11673 := shift hs t11673 105621835743233 0x9c20074e500030013760057d7000e0013a100583a001900167200585e00130044210031a5001a003fe2003202001a00433b00320400150043e8003333001a00439d0032ea000100471f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11674 : Good s t11674 := shift hs t11674 105621835743264 0x9bf0074e500030013ad0057d7000e00165700583a00190013a100585e00130044040031a5001a00435c003202001a003fe200320400150046e1003333001a0043e80032ea000100439d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11675 : Good s t11675 := shift hs t11675 105621835743232 0x7ff0074e500080009d50057d70005000adf0057fa001c0009bf00583a00090009c200585e00120023e000323f00150022e9003192000a0021ec003290000f0020a80031f400180013ad003202000d001376003204001a00243a0032a90007001d8900321e0005001d88003248000200165700333300160013a10032ea000d0016720033b6000d00478a0016ab00180044040012d8001700442100130d000f00435c0017b80009003fe20013d1001300433b0017f6001300452e0017f4001b00444e0013bb001300453600182600140046e100235e00050043e8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11676 : Good s t11676 := shift hs t11676 105621835743232 0xb3d00587b00100009d50057d7000a000adf0057fa00180009bf00583a00170009c200585e000a0019ce00349f00070023e000323f001200222d0031ac001d0020e10031a800030022e900319200120020e00031cd00090020c00031ba0012001ac00031a600180015f40031a5000d001b050031db0019001a770031f900020021ec003290001e0020a80031f4000f0013ad0032020016001376003204001000243a0032a90003001d8900321e000d001d88003248001800165700333300080013a10032ea000d0016720033b6001d00478a0016ab00060040da00127c00030040d90012fc00060044040012d8001200442100130d0017004205001a5b000900410d0015e2001b004246001a890002003fe20013d1000200433b0017f6000b00452e0017f4000100444e0013bb0003004536001826000b0046e100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11677 : Good s t11677 := shift hs t11677 105621835744256 0xadf0074e500030020a80057d7000e001d8900583a0019001d8800585e001300459f0031a5001a00448f003202001a00447c003204001500452e003333001a00444e0032ea00010045360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11678 : Good s t11678 := shift hs t11678 105621835743232 0x7ff0074e50002000ab60057e4001c0009d50057d70004000adf0057fa001b0009bf00583a00160009c200585e000d0019ce00349f00150023e000323f000a00222d0031ac000a0022e90031920015001ac00031a60018001b050031db0005001a770031f900020021ec00329000130020a80031f400090013ad0032020018001376003204001100243a0032a90014001d8900321e0002001d88003248000c00165700333300060013a10032ea000b0016720033b6000b00478a0016ab000700459f0016fc0018004205001a5b001b00410d0015e20013004246001a89001400448f00139a001800447c001397001100435c0017b8000e003fe20013d1000b00433b0017f6000b00452e0017f4001c00444e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11679 : Good s t11679 := shift hs t11679 105621835776000 0x9d50074e500030021ec0057d7000e0013ad00583a001900137600585e001300444a0031a5001a004604003202001a0045ee003204001500435c003333001a003fe20032ea000100433b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11680 : Good s t11680 := shift hs t11680 106652627894274 0x89b0074e50003000f450057d7000e000f0d00583a00190011f200585e00130038b80031a5001a0037af003202001a003b910032040015003a05003333001a0039e00032ea0001003ef70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11681 : Good s t11681 := shift hs t11681 106652627895296 0x4ec0074e500030007ab0057d7000e00073900583a001900077600585e0013000f420031a5001a000d08003202001a000d850032040015000eec003333001a000d2d0032ea0001000f770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11682 : Good s t11682 := shift hs t11682 106652627895297 0x7760074e50003000d850057d7000e000d2d00583a0019000f7700585e00130039be0031a5001a0035d6003202001a00392b00320400150037b9003333001a0037c60032ea0001003bba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11683 : Good s t11683 := shift hs t11683 106652627959808 0x8680074e500030018cc0057d7000e000ea400583a0019000f6900585e0013003ca80031a5001a003ed8003202001a003efc00320400150039ce003333001a0037ad0032ea0001003b820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells207 : List ℕ := [rawCell13248, rawCell13249, rawCell13250, rawCell13251, rawCell13252, rawCell13253, rawCell13254, rawCell13255, rawCell13256, rawCell13257, rawCell13258, rawCell13259, rawCell13260, rawCell13261, rawCell13262, rawCell13263, rawCell13264, rawCell13265, rawCell13266, rawCell13267, rawCell13268, rawCell13269, rawCell13270, rawCell13271, rawCell13272, rawCell13273, rawCell13274, rawCell13275, rawCell13276, rawCell13277, rawCell13278, rawCell13279, rawCell13280, rawCell13281, rawCell13282, rawCell13283, rawCell13284, rawCell13285, rawCell13286, rawCell13287, rawCell13288, rawCell13289, rawCell13290, rawCell13291, rawCell13292, rawCell13293, rawCell13294, rawCell13295, rawCell13296, rawCell13297, rawCell13298, rawCell13299, rawCell13300, rawCell13301, rawCell13302, rawCell13303, rawCell13304, rawCell13305, rawCell13306, rawCell13307, rawCell13308, rawCell13309, rawCell13310, rawCell13311]
noncomputable def group207 : Short.Bucket s stream stride := ⟨cells207,by decide +kernel,directPush (x:=rawCell13248) (by decide +kernel) q11620 (directPush (x:=rawCell13249) (by decide +kernel) q11621 (directPush (x:=rawCell13250) (by decide +kernel) q11622 (directPush (x:=rawCell13251) (by decide +kernel) q11623 (directPush (x:=rawCell13252) (by decide +kernel) q11624 (directPush (x:=rawCell13253) (by decide +kernel) q11625 (directPush (x:=rawCell13254) (by decide +kernel) q11626 (directPush (x:=rawCell13255) (by decide +kernel) q11627 (directPush (x:=rawCell13256) (by decide +kernel) q11628 (directPush (x:=rawCell13257) (by decide +kernel) q11629 (directPush (x:=rawCell13258) (by decide +kernel) q11630 (directPush (x:=rawCell13259) (by decide +kernel) q11631 (directPush (x:=rawCell13260) (by decide +kernel) q11632 (directPush (x:=rawCell13261) (by decide +kernel) q11633 (directPush (x:=rawCell13262) (by decide +kernel) q11634 (directPush (x:=rawCell13263) (by decide +kernel) q11635 (directPush (x:=rawCell13264) (by decide +kernel) q11636 (directPush (x:=rawCell13265) (by decide +kernel) q11637 (directPush (x:=rawCell13266) (by decide +kernel) q11638 (directPush (x:=rawCell13267) (by decide +kernel) q11639 (directPush (x:=rawCell13268) (by decide +kernel) q11640 (directPush (x:=rawCell13269) (by decide +kernel) q11641 (directPush (x:=rawCell13270) (by decide +kernel) q11642 (directPush (x:=rawCell13271) (by decide +kernel) q11643 (directPush (x:=rawCell13272) (by decide +kernel) q11644 (directPush (x:=rawCell13273) (by decide +kernel) q11645 (directPush (x:=rawCell13274) (by decide +kernel) q11646 (directPush (x:=rawCell13275) (by decide +kernel) q11647 (directPush (x:=rawCell13276) (by decide +kernel) q11648 (directPush (x:=rawCell13277) (by decide +kernel) q11649 (directPush (x:=rawCell13278) (by decide +kernel) q11650 (directPush (x:=rawCell13279) (by decide +kernel) q11651 (directPush (x:=rawCell13280) (by decide +kernel) q11652 (directPush (x:=rawCell13281) (by decide +kernel) q11653 (directPush (x:=rawCell13282) (by decide +kernel) q11654 (directPush (x:=rawCell13283) (by decide +kernel) q11655 (directPush (x:=rawCell13284) (by decide +kernel) q11656 (directPush (x:=rawCell13285) (by decide +kernel) q11657 (directPush (x:=rawCell13286) (by decide +kernel) q11658 (directPush (x:=rawCell13287) (by decide +kernel) q11659 (directPush (x:=rawCell13288) (by decide +kernel) q11660 (directPush (x:=rawCell13289) (by decide +kernel) q11661 (directPush (x:=rawCell13290) (by decide +kernel) q11662 (directPush (x:=rawCell13291) (by decide +kernel) q11663 (directPush (x:=rawCell13292) (by decide +kernel) q11664 (directPush (x:=rawCell13293) (by decide +kernel) q11665 (directPush (x:=rawCell13294) (by decide +kernel) q11666 (directPush (x:=rawCell13295) (by decide +kernel) q11667 (directPush (x:=rawCell13296) (by decide +kernel) q11668 (directPush (x:=rawCell13297) (by decide +kernel) q11669 (directPush (x:=rawCell13298) (by decide +kernel) q11670 (directPush (x:=rawCell13299) (by decide +kernel) q11671 (directPush (x:=rawCell13300) (by decide +kernel) q11672 (directPush (x:=rawCell13301) (by decide +kernel) q11673 (directPush (x:=rawCell13302) (by decide +kernel) q11674 (directPush (x:=rawCell13303) (by decide +kernel) q11675 (directPush (x:=rawCell13304) (by decide +kernel) q11676 (directPush (x:=rawCell13305) (by decide +kernel) q11677 (directPush (x:=rawCell13306) (by decide +kernel) q11678 (directPush (x:=rawCell13307) (by decide +kernel) q11679 (directPush (x:=rawCell13308) (by decide +kernel) q11680 (directPush (x:=rawCell13309) (by decide +kernel) q11681 (directPush (x:=rawCell13310) (by decide +kernel) q11682 (directPush (x:=rawCell13311) (by decide +kernel) q11683 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q11684 : Good s t11684 := Bundle.recover ready fiveMask_ok wiredM105R24S0 0 (by decide) t11684 q11460 (by decide +kernel) (by decide +kernel)
lemma q11685 : Good s t11685 := Bundle.recover ready fiveMask_ok wiredM105R24S0 5 (by decide) t11685 q11464 (by decide +kernel) (by decide +kernel)
lemma q11686 : Good s t11686 := Bundle.recover ready fiveMask_ok wiredM105R24S0 10 (by decide) t11686 q11452 (by decide +kernel) (by decide +kernel)
lemma q11687 : Good s t11687 := shift hs t11687 106652628942848 0x4f30074e5000300073a0057d7000e00070100583a001900075b00585e0013000e890031a5001a000c96003202001a000cfb0032040015000e0d003333001a000cd00032ea0001000ed30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11688 : Good s t11688 := shift hs t11688 106652628942849 0x75b0074e50003000cfb0057d7000e000cd000583a0019000ed300585e00130039cc0031a5001a003589003202001a0038c0003204001500378f003333001a0037a00032ea0001003b7e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11689 : Good s t11689 := shift hs t11689 106652628942848 0x4f30074e5000800073a0057d700050007500057fa001c00070100583a000900075b00585e00120011d400323f0015000dd6003192000a001310003290000f000d690031f40018000c96003202000d000cfb003204001a000f420032a90007000cf600321e0005000d740032480002000e0d0033330016000cd00032ea000d000ed30033b6000d003c1e0016ab00180038360012d800170039cc00130d000f0037860017b800090035890013d100130038c00017f600130037510017f4001b0035b00013bb00130038b800182600140039ac00235e000500378f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11690 : Good s t11690 := shift hs t11690 106652628942848 0x82600587b001000073a0057d7000a0007500057fa001800070100583a001700075b00585e000a00152600349f00070011d400323f00120017a20031ac001d0012b70031a80003000dd600319200120011ab0031cd00090012c40031ba0012000f460031a60018000e890031a5000d00122f0031db00190012ed0031f90002001310003290001e000d690031f4000f000c960032020016000cfb0032040010000f420032a90003000cf600321e000d000d740032480018000e0d0033330008000cd00032ea000d000ed30033b6001d003c1e0016ab000600380500127c00030039340012fc00060038360012d800120039cc00130d0017003bcb001a5b0009003a060015e2001b003c0f001a8900020035890013d100020038c00017f6000b0037510017f400010035b00013bb00030038b8001826000b0039ac00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11691 : Good s t11691 := shift hs t11691 106652628943872 0x7500074e50003000d690057d7000e000cf600583a0019000d7400585e0013003c840031a5001a0035a8003202001a0036760032040015003751003333001a0035b00032ea00010038b80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11692 : Good s t11692 := shift hs t11692 106652628942848 0x4f30074e5000200084c0057e4001c00073a0057d700040007500057fa001b00070100583a001600075b00585e000d00152600349f00150011d400323f000a0017a20031ac000a000dd60031920015000f460031a6001800122f0031db00050012ed0031f900020013100032900013000d690031f40009000c960032020018000cfb0032040011000f420032a90014000cf600321e0002000d74003248000c000e0d0033330006000cd00032ea000b000ed30033b6000b003c1e0016ab0007003c840016fc0018003bcb001a5b001b003a060015e20013003c0f001a8900140035a800139a001800367600139700110037860017b8000e0035890013d1000b0038c00017f6000b0037510017f4001c0035b00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11693 : Good s t11693 := shift hs t11693 106652628975616 0x73a0074e500030013100057d7000e000c9600583a0019000cfb00585e00130038910031a5001a003930003202001a0039640032040015003786003333001a0035890032ea00010038c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11694 : Good s t11694 := shift hs t11694 106652629991424 0x84c0074e50003000f460057d7000e00122f00583a00190012ed00585e0013003d030031a5001a003805003202001a0039340032040015003bcb003333001a003a060032ea0001003c0f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11695 : Good s t11695 := shift hs t11695 106652627894272 0x56c0074e500030004d90057d7000e00046000583a001900052900585e00130007500031a5001a000704003202001a0007540032040015000819003333001a00075e0032ea000100089b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11696 : Good s t11696 := shift hs t11696 106652661448704 0x57f0074e500030008220057d7000e0007fa00583a001900083000585e0013000dd60031a5001a000d62003202001a000ddb0032040015000f74003333001a000d770032ea00010010170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11697 : Good s t11697 := shift hs t11697 106652661448705 0x8300074e50003000ddb0057d7000e000d7700583a001900101700585e0013003a900031a5001a00379d003202001a0039cb0032040015003a1d003333001a003a4d0032ea0001003d460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11698 : Good s t11698 := shift hs t11698 106652661448736 0x7fa0074e50003000d620057d7000e000f7400583a0019000d7700585e0013003a650031a5001a0039e5003202001a00379d0032040015003d22003333001a003a1d0032ea0001003a4d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11699 : Good s t11699 := shift hs t11699 106652627894272 0x56c0074e500080004d90057d700050004ec0057fa001c00046000583a000900052900585e001200073300323f001500082c003192000a000868003290000f0007ab0031f40018000704003202000d000754003204001a0008890032a9000700073900321e00050007760032480002000819003333001600075e0032ea000d00089b0033b6000d000f460016ab0018000cf60012d80017000d7400130d000f000e7f0017b80009000cfd0013d10013000f450017f60013000eec0017f4001b000d2d0013bb0013000f7700182600140010a500235e0005000ed8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11700 : Good s t11700 := shift hs t11700 106652661448704 0x57f0074e500080008220057d7000500082c0057fa001c0007fa00583a000900083000585e001200180f00323f0015001beb003192000a0017ca003290000f0014b30031f40018000d62003202000d000ddb003204001a00177b0032a9000700123a00321e00050014d90032480002000f740033330016000d770032ea000d0010170033b6000d003d2d0016ab0018003a650012d80017003a9000130d000f0039e50017b8000900379d0013d100130039cb0017f60013003b890017f4001b003a340013bb0013003bb20018260014003d2200235e0005003a1d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11701 : Good s t11701 := shift hs t11701 106652661448704 0xb4900587b00100008220057d7000a00082c0057fa00180007fa00583a001700083000585e000a001ab900349f000700180f00323f0012001b930031ac001d001bb40031a80003001beb0031920012001bee0031cd0009001bd30031ba00120012b70031a60018000dd60031a5000d0011ab0031db00190012c40031f900020017ca003290001e0014b30031f4000f000d620032020016000ddb003204001000177b0032a9000300123a00321e000d0014d90032480018000f740033330008000d770032ea000d0010170033b6001d003d2d0016ab00060038b000127c00030038c50012fc0006003a650012d80012003a9000130d00170039a6001a5b00090038cc0015e2001b00399f001a89000200379d0013d100020039cb0017f6000b003b890017f40001003a340013bb0003003bb2001826000b003d2200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11702 : Good s t11702 := shift hs t11702 106652661449728 0x82c0074e500030014b30057d7000e00123a00583a00190014d900585e0013003b4a0031a5001a003a23003202001a003a770032040015003b89003333001a003a340032ea0001003bb20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11703 : Good s t11703 := shift hs t11703 106652661448704 0x57f0074e500020008260057e4001c0008220057d7000400082c0057fa001b0007fa00583a001600083000585e000d001ab900349f001500180f00323f000a001b930031ac000a001beb00319200150012b70031a600180011ab0031db00050012c40031f900020017ca00329000130014b30031f40009000d620032020018000ddb003204001100177b0032a9001400123a00321e00020014d9003248000c000f740033330006000d770032ea000b0010170033b6000b003d2d0016ab0007003b4a0016fc00180039a6001a5b001b0038cc0015e2001300399f001a890014003a2300139a0018003a7700139700110039e50017b8000e00379d0013d1000b0039cb0017f6000b003b890017f4001c003a340013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11704 : Good s t11704 := shift hs t11704 106652661481472 0x8220074e500030017ca0057d7000e000d6200583a0019000ddb00585e0013003a160031a5001a003b6e003202001a003b7200320400150039e5003333001a00379d0032ea00010039cb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11705 : Good s t11705 := shift hs t11705 106652662497280 0x8260074e500030012b70057d7000e0011ab00583a00190012c400585e001300399a0031a5001a0038b0003202001a0038c500320400150039a6003333001a0038cc0032ea000100399f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11706 : Good s t11706 := shift hs t11706 106652695003136 0xb490074e50003001bb40057d7000e001bee00583a0019001bd300585e0013003f6f0031a5001a003f56003202001a003f8f003204001500403c003333001a003f980032ea000100406a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11707 : Good s t11707 := shift hs t11707 106653701636128 0x7d20074e50003000d710057d7000e000f6a00583a0019000d8800585e00130039890031a5001a00394e003202001a0036ff0032040015003bea003333001a00394d0032ea00010039720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11708 : Good s t11708 := shift hs t11708 106653701636096 0x5920074e500080007dd0057d700050009260057fa001c0007d200583a000900080100585e001200174200323f001500192c003192000a0015f5003290000f0014590031f40018000d71003202000d000d7c003204001a0017800032a9000700148300321e000500147a0032480002000f6a0033330016000d880032ea000d000f6b0033b6000d003c710016ab00180039890012d800170039e200130d000f00394e0017b800090036ff0013d100130039610017f60013003aef0017f4001b0039b90013bb0013003b2b0018260014003bea00235e000500394d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11709 : Good s t11709 := shift hs t11709 106653701636096 0xa7200587b00100007dd0057d7000a0009260057fa00180007d200583a001700080100585e000a0019e700349f000700174200323f00120019580031ac001d0018860031a8000300192c003192001200187c0031cd000900186f0031ba00120012a40031a60018000e720031a5000d0012be0031db00190012e30031f900020015f5003290001e0014590031f4000f000d710032020016000d7c00320400100017800032a9000300148300321e000d00147a0032480018000f6a0033330008000d880032ea000d000f6b0033b6001d003c710016ab000600386200127c00030038550012fc00060039890012d800120039e200130d001700393c001a5b000900386f0015e2001b003931001a8900020036ff0013d100020039610017f6000b003aef0017f400010039b90013bb0003003b2b001826000b003bea00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11710 : Good s t11710 := shift hs t11710 106653701637120 0x9260074e500030014590057d7000e00148300583a001900147a00585e0013003ab70031a5001a0039bb003202001a0039ae0032040015003aef003333001a0039b90032ea0001003b2b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11711 : Good s t11711 := shift hs t11711 106653701636096 0x5920074e5000200093f0057e4001c0007dd0057d700040009260057fa001b0007d200583a001600080100585e000d0019e700349f001500174200323f000a0019580031ac000a00192c00319200150012a40031a600180012be0031db00050012e30031f900020015f500329000130014590031f40009000d710032020018000d7c00320400110017800032a9001400148300321e000200147a003248000c000f6a0033330006000d880032ea000b000f6b0033b6000b003c710016ab0007003ab70016fc001800393c001a5b001b00386f0015e20013003931001a8900140039bb00139a00180039ae001397001100394e0017b8000e0036ff0013d1000b0039610017f6000b003aef0017f4001c0039b90013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11712 : Good s t11712 := shift hs t11712 106653701668864 0x7dd0074e500030015f50057d7000e000d7100583a0019000d7c00585e00130039790031a5001a003acb003202001a003afd003204001500394e003333001a0036ff0032ea00010039610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11713 : Good s t11713 := shift hs t11713 106653702684672 0x93f0074e500030012a40057d7000e0012be00583a00190012e300585e00130038ea0031a5001a003862003202001a003855003204001500393c003333001a00386f0032ea00010039310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11714 : Good s t11714 := shift hs t11714 106653735190528 0xa720074e500030018860057d7000e00187c00583a001900186f00585e0013003b650031a5001a003b8d003202001a003b7d0032040015003c1d003333001a003b870032ea0001003c070033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11715 : Good s t11715 := shift hs t11715 106654775377920 0xaee0074e50003001b7f0057d7000e001bac00583a0019001baa00585e0013003e5b0031a5001a003e85003202001a003e780032040015003f35003333001a003e670032ea0001003f390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11716 : Good s t11716 := shift hs t11716 106686987632640 0x5a70074e5000300071e0057d7000e00073300583a001900076900585e0013000db10031a5001a000cdb003202001a000cd60032040015000e5c003333001a000cda0032ea0001000e530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11717 : Good s t11717 := shift hs t11717 106686987632641 0x7690074e50003000cd60057d7000e000cda00583a0019000e5300585e00130039130031a5001a0035fb003202001a0038b90032040015003877003333001a0038680032ea0001003b670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11718 : Good s t11718 := shift hs t11718 106686987632640 0x5a70074e5000800071e0057d700050008a70057fa001c00073300583a000900076900585e00120019ce00323f00150018fb003192000a001639003290000f00142b0031f40018000cdb003202000d000cd6003204001a00178c0032a900070013af00321e00050013fa0032480002000e5c0033330016000cda0032ea000d000e530033b6000d003b610016ab00180038980012d8001700391300130d000f00384c0017b800090035fb0013d100130038b90017f60013003a010017f4001b0038f70013bb0013003a070018260014003a9400235e0005003877001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11719 : Good s t11719 := shift hs t11719 106686987632640 0xa3500587b001000071e0057d7000a0008a70057fa001800073300583a001700076900585e000a00196300349f00070019ce00323f00120018c50031ac001d0017dd0031a800030018fb003192001200180f0031cd00090018070031ba00120011b80031a60018000db10031a5000d0011d40031db00190011d00031f90002001639003290001e00142b0031f4000f000cdb0032020016000cd6003204001000178c0032a900030013af00321e000d0013fa0032480018000e5c0033330008000cda0032ea000d000e530033b6001d003b610016ab00060036ad00127c00030036b30012fc00060038980012d8001200391300130d00170037e6001a5b00090036bf0015e2001b0037d7001a8900020035fb0013d100020038b90017f6000b003a010017f400010038f70013bb0003003a07001826000b003a9400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11720 : Good s t11720 := shift hs t11720 106686987633664 0x8a70074e5000300142b0057d7000e0013af00583a00190013fa00585e00130039ef0031a5001a003907003202001a0039060032040015003a01003333001a0038f70032ea0001003a070033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11721 : Good s t11721 := shift hs t11721 106686987632640 0x5a70074e500020008b80057e4001c00071e0057d700040008a70057fa001b00073300583a001600076900585e000d00196300349f00150019ce00323f000a0018c50031ac000a0018fb00319200150011b80031a600180011d40031db00050011d00031f90002001639003290001300142b0031f40009000cdb0032020018000cd6003204001100178c0032a900140013af00321e00020013fa003248000c000e5c0033330006000cda0032ea000b000e530033b6000b003b610016ab00070039ef0016fc00180037e6001a5b001b0036bf0015e200130037d7001a89001400390700139a0018003906001397001100384c0017b8000e0035fb0013d1000b0038b90017f6000b003a010017f4001c0038f70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11722 : Good s t11722 := shift hs t11722 106686987665408 0x71e0074e500030016390057d7000e000cdb00583a0019000cd600585e00130038b70031a5001a0039b6003202001a0039c7003204001500384c003333001a0035fb0032ea00010038b90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11723 : Good s t11723 := shift hs t11723 106687021187072 0xa350074e500030017dd0057d7000e00180f00583a001900180700585e0013003a3f0031a5001a003a7d003202001a003a850032040015003b2c003333001a003a840032ea0001003b1b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11724 : Good s t11724 := shift hs t11724 106688061374464 0xa3e0074e500030016f60057d7000e00174200583a001900177f00585e00130039d00031a5001a0039f9003202001a0039e60032040015003a66003333001a003a0b0032ea0001003aa00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11725 : Good s t11725 := shift hs t11725 107752139522048 0x6aa0074e500030008860057d7000e00089d00583a00190008c000585e00130010470031a5001a000ed1003202001a000edd003204001500110e003333001a000f0e0032ea00010011100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11726 : Good s t11726 := shift hs t11726 107752139522049 0x8c00074e50003000edd0057d7000e000f0e00583a001900111000585e0013003aed0031a5001a00375b003202001a003a2c003204001500398a003333001a0039770032ea0001003d3e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11727 : Good s t11727 := shift hs t11727 107752139522048 0x6aa0074e500080008860057d700050009f30057fa001c00089d00583a00090008c000585e001200196300323f0015001bcf003192000a001907003290000f00178b0031f40018000ed1003202000d000edd003204001a001a790032a9000700172200321e000500178a003248000200110e0033330016000f0e0032ea000d0011100033b6000d003d870016ab00180039a10012d80017003aed00130d000f0039870017b8000900375b0013d10013003a2c0017f60013003ba40017f4001b003aaa0013bb0013003bc70018260014003c3700235e000500398a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11728 : Good s t11728 := shift hs t11728 106652627894272 0x57f00587b00100004d90057d7000a0004ec0057fa001800046000583a001700052900585e000a00089d00349f000700073300323f00120008260031ac001d0008220031a8000300082c00319200120007fa0031cd00090008300031ba001200073a0031a600180007500031a5000d0007010031db001900075b0031f90002000868003290001e0007ab0031f4000f000704003202001600075400320400100008890032a9000300073900321e000d0007760032480018000819003333000800075e0032ea000d00089b0033b6001d000f460016ab0006000c9600127c0003000cfb0012fc0006000cf60012d80012000d7400130d0017000e0d001a5b0009000cd00015e2001b000ed3001a890002000cfd0013d10002000f450017f6000b000eec0017f40001000d2d0013bb0003000f77001826000b0010a500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11729 : Good s t11729 := shift hs t11729 107752139522048 0xad100587b00100008860057d7000a0009f30057fa001800089d00583a00170008c000585e000a001d1f00349f000700196300323f0012001bdd0031ac001d001ab40031a80003001bcf0031920012001ab90031cd0009001ac70031ba00120015180031a600180010470031a5000d0015260031db00190015300031f90002001907003290001e00178b0031f4000f000ed10032020016000edd0032040010001a790032a9000300172200321e000d00178a003248001800110e0033330008000f0e0032ea000d0011100033b6001d003d870016ab00060038ae00127c00030038c70012fc00060039a10012d80012003aed00130d0017003993001a5b00090038ed0015e2001b0039ad001a89000200375b0013d10002003a2c0017f6000b003ba40017f40001003aaa0013bb0003003bc7001826000b003c3700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11730 : Good s t11730 := shift hs t11730 107752139523072 0x9f30074e5000300178b0057d7000e00172200583a001900178a00585e0013003b8e0031a5001a003abd003202001a003aab0032040015003ba4003333001a003aaa0032ea0001003bc70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11731 : Good s t11731 := shift hs t11731 106652627894272 0x56c0074e500020004f30057e4001c0004d90057d700040004ec0057fa001b00046000583a001600052900585e000d00089d00349f001500073300323f000a0008260031ac000a00082c003192001500073a0031a600180007010031db000500075b0031f9000200086800329000130007ab0031f40009000704003202001800075400320400110008890032a9001400073900321e0002000776003248000c000819003333000600075e0032ea000b00089b0033b6000b000f460016ab0007000f420016fc0018000e0d001a5b001b000cd00015e20013000ed3001a890014000d0800139a0018000d850013970011000e7f0017b8000e000cfd0013d1000b000f450017f6000b000eec0017f4001c000d2d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11732 : Good s t11732 := shift hs t11732 107752139522048 0x6aa0074e500020009fe0057e4001c0008860057d700040009f30057fa001b00089d00583a00160008c000585e000d001d1f00349f001500196300323f000a001bdd0031ac000a001bcf00319200150015180031a600180015260031db00050015300031f90002001907003290001300178b0031f40009000ed10032020018000edd0032040011001a790032a9001400172200321e000200178a003248000c00110e0033330006000f0e0032ea000b0011100033b6000b003d870016ab0007003b8e0016fc0018003993001a5b001b0038ed0015e200130039ad001a890014003abd00139a0018003aab00139700110039870017b8000e00375b0013d1000b003a2c0017f6000b003ba40017f4001c003aaa0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11733 : Good s t11733 := shift hs t11733 107752139554816 0x8860074e500030019070057d7000e000ed100583a0019000edd00585e0013003a6a0031a5001a003bac003202001a003bd90032040015003987003333001a00375b0032ea0001003a2c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11734 : Good s t11734 := shift hs t11734 107752173076480 0xad10074e50003001ab40057d7000e001ab900583a0019001ac700585e0013003c6d0031a5001a003c64003202001a003c750032040015003d0d003333001a003c970032ea0001003cee0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11735 : Good s t11735 := shift hs t11735 107753213263872 0xac80074e50003001a520057d7000e0019e700583a0019001a5e00585e0013003b6f0031a5001a003b75003202001a003ba70032040015003c26003333001a003b9d0032ea0001003c220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11736 : Good s t11736 := shift hs t11736 140737488355360 0x9b40074e50003000b1d0057d7000e000b4400583a0019000b3b00585e0013001bf00031a5001a0019bb003202001a0018540032040015001d4e003333001a001a780032ea0001001c3c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11737 : Good s t11737 := shift hs t11737 140737488355361 0xb3b0074e500030018540057d7000e001a7800583a0019001c3c00585e001300417b0031a5001a003e89003202001a00407900320400150042c1003333001a00430c0032ea00010045200033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11738 : Good s t11738 := shift hs t11738 140737488355392 0xb440074e500030019bb0057d7000e001d4e00583a0019001a7800585e00130042fc0031a5001a004195003202001a003e890032040015004678003333001a0042c10032ea000100430c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11739 : Good s t11739 := shift hs t11739 140737488355360 0x9b40074e50008000b1d0057d70005000b5c0057fa001c000b4400583a0009000b3b00585e00120016fb00323f001500245a003192000a0021b7003290000f0020110031f400180019bb003202000d001854003204001a00265c0032a9000700218d00321e00050020580032480002001d4e0033330016001a780032ea000d001c3c0033b6000d0046450016ab00180042fc0012d8001700417b00130d000f0041950017b80009003e890013d100130040790017f600130043fe0017f4001b00424d0013bb001300423a001826001400467800235e00050042c1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11740 : Good s t11740 := shift hs t11740 140737488355360 0xb7600587b0010000b1d0057d7000a000b5c0057fa0018000b4400583a0017000b3b00585e000a00132600349f00070016fb00323f00120024690031ac001d001fcc0031a8000300245a003192001200213c0031cd0009001fe50031ba00120020520031a60018001bf00031a5000d0021770031db001900200f0031f900020021b7003290001e0020110031f4000f0019bb0032020016001854003204001000265c0032a9000300218d00321e000d0020580032480018001d4e0033330008001a780032ea000d001c3c0033b6001d0046450016ab000600423b00127c00030040d60012fc00060042fc0012d8001200417b00130d0017004415001a5b000900428d0015e2001b0042a1001a890002003e890013d100020040790017f6000b0043fe0017f4000100424d0013bb000300423a001826000b00467800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11741 : Good s t11741 := shift hs t11741 140737488356384 0xb5c0074e500030020110057d7000e00218d00583a001900205800585e00130042e90031a5001a00422b003202001a00410e00320400150043fe003333001a00424d0032ea000100423a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11742 : Good s t11742 := shift hs t11742 140737488356352 0xb1e0074e50008000ce40057d70005000d4d0057fa001c000b5c00583a0009000cc500585e001200210d00323f0015002873003192000a0028b1003290000f0028710031f40018002011003202000d0026d3003204001a0029c20032a9000700265c00321e0005002a09003248000200218d00333300160020580032ea000d0027980033b6000d0048ac0016ab00180042e90012d80017004b2300130d000f00422b0017b8000900410e0013d100130049eb0017f60013004d300017f4001b004d190013bb0013004d0d00182600140043fe00235e000500424d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11743 : Good s t11743 := shift hs t11743 140737488356352 0xcf800587b0010000ce40057d7000a000d4d0057fa0018000b5c00583a0017000cc500585e000a001efa00349f000700210d00323f00120026c90031ac001d00276c0031a80003002873003192001200245a0031cd000900277c0031ba00120026760031a600180027730031a5000d001bf00031db001900267b0031f900020028b1003290001e0028710031f4000f00201100320200160026d300320400100029c20032a9000300265c00321e000d002a09003248001800218d00333300080020580032ea000d0027980033b6001d0048ac0016ab000600406500127c000300475e0012fc00060042e90012d80012004b2300130d00170042fc001a5b000900417b0015e2001b004996001a89000200410e0013d100020049eb0017f6000b004d300017f40001004d190013bb0003004d0d001826000b0043fe00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11744 : Good s t11744 := shift hs t11744 140737488357376 0xd4d0074e500030028710057d7000e00265c00583a0019002a0900585e0013004c920031a5001a004c50003202001a004d5c0032040015004d30003333001a004d190032ea0001004d0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11745 : Good s t11745 := shift hs t11745 140737488356352 0xb1e0074e50002000caa0057e4001c000ce40057d70004000d4d0057fa001b000b5c00583a0016000cc500585e000d001efa00349f001500210d00323f000a0026c90031ac000a00287300319200150026760031a60018001bf00031db000500267b0031f900020028b100329000130028710031f4000900201100320200180026d300320400110029c20032a9001400265c00321e0002002a09003248000c00218d00333300060020580032ea000b0027980033b6000b0048ac0016ab0007004c920016fc00180042fc001a5b001b00417b0015e20013004996001a890014004c5000139a0018004d5c001397001100422b0017b8000e00410e0013d1000b0049eb0017f6000b004d300017f4001c004d190013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11746 : Good s t11746 := Bundle.recover ready fiveMask_ok wiredM105R28S0 0 (by decide) t11746 q11413 (by decide +kernel) (by decide +kernel)
lemma q11747 : Good s t11747 := shift hs t11747 140737488388096 0xb180074e50003000d3a0057d7000e000b1d00583a0019000cb400585e00130026760031a5001a0021b7003202001a00279000320400150019bb003333001a0018540032ea00010027bd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells208 : List ℕ := [rawCell13312, rawCell13313, rawCell13314, rawCell13315, rawCell13316, rawCell13317, rawCell13318, rawCell13319, rawCell13320, rawCell13321, rawCell13322, rawCell13323, rawCell13324, rawCell13325, rawCell13326, rawCell13327, rawCell13328, rawCell13329, rawCell13330, rawCell13331, rawCell13332, rawCell13333, rawCell13334, rawCell13335, rawCell13336, rawCell13337, rawCell13338, rawCell13339, rawCell13340, rawCell13341, rawCell13342, rawCell13343, rawCell13344, rawCell13345, rawCell13346, rawCell13347, rawCell13348, rawCell13349, rawCell13350, rawCell13351, rawCell13352, rawCell13353, rawCell13354, rawCell13355, rawCell13356, rawCell13357, rawCell13358, rawCell13359, rawCell13360, rawCell13361, rawCell13362, rawCell13363, rawCell13364, rawCell13365, rawCell13366, rawCell13367, rawCell13368, rawCell13369, rawCell13370, rawCell13371, rawCell13372, rawCell13373, rawCell13374, rawCell13375]
noncomputable def group208 : Short.Bucket s stream stride := ⟨cells208,by decide +kernel,directPush (x:=rawCell13312) (by decide +kernel) q11684 (directPush (x:=rawCell13313) (by decide +kernel) q11685 (directPush (x:=rawCell13314) (by decide +kernel) q11686 (directPush (x:=rawCell13315) (by decide +kernel) q11687 (directPush (x:=rawCell13316) (by decide +kernel) q11688 (directPush (x:=rawCell13317) (by decide +kernel) q11689 (directPush (x:=rawCell13318) (by decide +kernel) q11690 (directPush (x:=rawCell13319) (by decide +kernel) q11691 (directPush (x:=rawCell13320) (by decide +kernel) q11692 (directPush (x:=rawCell13321) (by decide +kernel) q11693 (directPush (x:=rawCell13322) (by decide +kernel) q11694 (directPush (x:=rawCell13323) (by decide +kernel) q11695 (directPush (x:=rawCell13324) (by decide +kernel) q11696 (directPush (x:=rawCell13325) (by decide +kernel) q11697 (directPush (x:=rawCell13326) (by decide +kernel) q11698 (directPush (x:=rawCell13327) (by decide +kernel) q11699 (directPush (x:=rawCell13328) (by decide +kernel) q11700 (directPush (x:=rawCell13329) (by decide +kernel) q11701 (directPush (x:=rawCell13330) (by decide +kernel) q11702 (directPush (x:=rawCell13331) (by decide +kernel) q11703 (directPush (x:=rawCell13332) (by decide +kernel) q11704 (directPush (x:=rawCell13333) (by decide +kernel) q11705 (directPush (x:=rawCell13334) (by decide +kernel) q11706 (directPush (x:=rawCell13335) (by decide +kernel) q11707 (directPush (x:=rawCell13336) (by decide +kernel) q11708 (directPush (x:=rawCell13337) (by decide +kernel) q11709 (directPush (x:=rawCell13338) (by decide +kernel) q11710 (directPush (x:=rawCell13339) (by decide +kernel) q11711 (directPush (x:=rawCell13340) (by decide +kernel) q11712 (directPush (x:=rawCell13341) (by decide +kernel) q11713 (directPush (x:=rawCell13342) (by decide +kernel) q11714 (directPush (x:=rawCell13343) (by decide +kernel) q11715 (directPush (x:=rawCell13344) (by decide +kernel) q11716 (directPush (x:=rawCell13345) (by decide +kernel) q11717 (directPush (x:=rawCell13346) (by decide +kernel) q11718 (directPush (x:=rawCell13347) (by decide +kernel) q11719 (directPush (x:=rawCell13348) (by decide +kernel) q11720 (directPush (x:=rawCell13349) (by decide +kernel) q11721 (directPush (x:=rawCell13350) (by decide +kernel) q11722 (directPush (x:=rawCell13351) (by decide +kernel) q11723 (directPush (x:=rawCell13352) (by decide +kernel) q11724 (directPush (x:=rawCell13353) (by decide +kernel) q11725 (directPush (x:=rawCell13354) (by decide +kernel) q11726 (directPush (x:=rawCell13355) (by decide +kernel) q11727 (directPush (x:=rawCell13356) (by decide +kernel) q11728 (directPush (x:=rawCell13357) (by decide +kernel) q11729 (directPush (x:=rawCell13358) (by decide +kernel) q11730 (directPush (x:=rawCell13359) (by decide +kernel) q11731 (directPush (x:=rawCell13360) (by decide +kernel) q11732 (directPush (x:=rawCell13361) (by decide +kernel) q11733 (directPush (x:=rawCell13362) (by decide +kernel) q11734 (directPush (x:=rawCell13363) (by decide +kernel) q11735 (directPush (x:=rawCell13364) (by decide +kernel) q11736 (directPush (x:=rawCell13365) (by decide +kernel) q11737 (directPush (x:=rawCell13366) (by decide +kernel) q11738 (directPush (x:=rawCell13367) (by decide +kernel) q11739 (directPush (x:=rawCell13368) (by decide +kernel) q11740 (directPush (x:=rawCell13369) (by decide +kernel) q11741 (directPush (x:=rawCell13370) (by decide +kernel) q11742 (directPush (x:=rawCell13371) (by decide +kernel) q11743 (directPush (x:=rawCell13372) (by decide +kernel) q11744 (directPush (x:=rawCell13373) (by decide +kernel) q11745 (directPush (x:=rawCell13374) (by decide +kernel) q11746 (directPush (x:=rawCell13375) (by decide +kernel) q11747 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q11748 : Good s t11748 := shift hs t11748 140737488388097 0xcb40074e500030027900057d7000e00185400583a00190027bd00585e001300475e0031a5001a004247003202001a004b450032040015003e89003333001a0040790032ea0001004b410033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11749 : Good s t11749 := shift hs t11749 140737488388128 0xb1d0074e500030021b70057d7000e0019bb00583a001900185400585e00130040650031a5001a0043ca003202001a0042470032040015004195003333001a003e890032ea00010040790033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11750 : Good s t11750 := shift hs t11750 140737488388096 0xb180074e50008000d3a0057d70005000ce40057fa001c000b1d00583a0009000cb400585e00120013f600323f001500276c003192000a0029b5003290000f0028b10031f400180021b7003202000d002790003204001a0028710032a9000700201100321e00050026d300324800020019bb00333300160018540032ea000d0027bd0033b6000d004b610016ab00180040650012d8001700475e00130d000f0043ca0017b800090042470013d10013004b450017f6001300422b0017f4001b00410e0013bb00130049eb001826001400419500235e0005003e89001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11751 : Good s t11751 := shift hs t11751 140737488388096 0xcfc00587b0010000d3a0057d7000a000ce40057fa0018000b1d00583a0017000cb400585e000a00106600349f00070013f600323f00120027640031ac001d00288a0031a8000300276c0031920012001fcc0031cd00090026f00031ba00120027f40031a600180026760031a5000d0020520031db00190026500031f900020029b5003290001e0028b10031f4000f0021b7003202001600279000320400100028710032a9000300201100321e000d0026d300324800180019bb00333300080018540032ea000d0027bd0033b6001d004b610016ab0006004a5600127c0003004a370012fc00060040650012d8001200475e00130d001700423b001a5b00090040d60015e2001b0048e0001a8900020042470013d10002004b450017f6000b00422b0017f4000100410e0013bb00030049eb001826000b00419500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11752 : Good s t11752 := shift hs t11752 140737488389120 0xce40074e500030028b10057d7000e00201100583a00190026d300585e0013004b200031a5001a004b75003202001a004b84003204001500422b003333001a00410e0032ea00010049eb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11753 : Good s t11753 := shift hs t11753 140737488388096 0xb180074e50002000c920057e4001c000d3a0057d70004000ce40057fa001b000b1d00583a0016000cb400585e000d00106600349f00150013f600323f000a0027640031ac000a00276c00319200150027f40031a600180020520031db00050026500031f900020029b500329000130028b10031f400090021b7003202001800279000320400110028710032a9001400201100321e00020026d3003248000c0019bb00333300060018540032ea000b0027bd0033b6000b004b610016ab0007004b200016fc001800423b001a5b001b0040d60015e200130048e0001a890014004b7500139a0018004b8400139700110043ca0017b8000e0042470013d1000b004b450017f6000b00422b0017f4001c00410e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11754 : Good s t11754 := Bundle.recover ready fiveMask_ok wiredM105R28S0 5 (by decide) t11754 q11448 (by decide +kernel) (by decide +kernel)
lemma q11755 : Good s t11755 := shift hs t11755 140737489403936 0xb5b0074e500030020520057d7000e00217700583a001900200f00585e00130042120031a5001a00423b003202001a0040d60032040015004415003333001a00428d0032ea00010042a10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11756 : Good s t11756 := shift hs t11756 140771849142272 0xb6d0074e5000300212f0057d7000e00206400583a001900213100585e00130040d50031a5001a004040003202001a004056003204001500410a003333001a0040800032ea00010041270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11757 : Good s t11757 := shift hs t11757 141836999983136 0x9ce0074e500030010660057d7000e00132600583a00190010c000585e001300387a0031a5001a003677003202001a0034ff0032040015003938003333001a0036ec0032ea000100370d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11758 : Good s t11758 := shift hs t11758 141837001031680 0xb600074e50003001ff10057d7000e001ed700583a0019001fe600585e0013003e6a0031a5001a003e40003202001a003e140032040015003e8c003333001a003dfc0032ea0001003e9e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11759 : Good s t11759 := shift hs t11759 141871359721472 0xb200074e500030019dc0057d7000e001a0200583a00190019ed00585e00130037aa0031a5001a0037d8003202001a0037cc0032040015003816003333001a0037f40032ea000100380c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q11760 : Good s t11760 := shift hs t11760 142936511610880 0xb4c0074e50003001d630057d7000e001d8400583a0019001dcd00585e00130039e70031a5001a003a15003202001a0039fa0032040015003a48003333001a003a270032ea0001003a680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private noncomputable def subtotal1628Part0Value : ℕ := Short.expand stream stride subtotal1628Part0Short
private theorem subtotal1628Part0Correct : Good s subtotal1628Part0Value :=
  Short.verify (d:=stride) hs stream_ok subtotal1628Part0Value [(0x3000000000000000000000000000000000000000000000,group22), (0x400f002600037844ce058000f00004b4000001b04c004800000014e800f,group24), (0x303030a0361c6867242ff11427f830480090000000000b800e001490949504400a82200001c05400,group25), (0x8e6eda3bcd632400028b1122eda000000000000000000026c51a1e8caaaae0b74e5ae9e83cd55d81,group26), (0x1e116ae2caee66dcabcf740c5f27b20be0956,group27), (0x17000700000e002e001400000000027e00220040d500017b80000000000000,group28), (0xc22f637891714dc00000000000000000000000000000000000000000000000000000000000000000,group29), (0xb611e91f701ee1216084bef71d377626cb5718d89f4083f9f944538135c29886671a787c545dc9f8,group30), (0x582a15d782c10bd09d66dfb94c1200,group31), (0x4001005c0038000000000000a0000000000000000000000000000000014000000000000000000000,group32), (0x6800f00000000000033a83e20400002012003c000280300000e800200000000000008001400,group33), (0x2c006032001c00002230000c0680010000d03400001b07400180006826003000c000b5800090217,group34), (0x54400980000000000003f64d3f02c0001c078001004004b81700000800005000004c0800120e0011,group35), (0x1ed77581d0036ee6a52b6440502c535760c83a0,group36), (0xf332c3be8f0112b24a29f23c0f022038000000000016700017be287e000000000002c00023428c17,group37), (0x90693382420680200007041e79aaa6d6254c976c126a2e5ef9210d6ae42ea6cb5a48a2ca8e85e9d1,group38), (0xe342005317639e3549e5c6b99c5cf05846a38017eb3825477430b80762106e8007e5e64213ea0220,group39), (0x1d272cc8bcc9b715b5afa3627d5432687dcb2b063c5c7540147e3a8e4303d7350087c6dd8ebc5e7e,group40), (0x621983483b4cb82f4cfa859ca875c8106a2d96c7d34ecb615e6e7b83d9cae61a6bae331c225741d0,group41), (0xe594ea037ac8c5726c14aeb244e3a9a278cd2dd43448ace0298d4c31ceaee359c2467e1522750269,group42), (0x4eb65c6009509db511623ef4c6687398472a840e1a74c398600526a001233eb5b24c00e80195202c,group43), (0x110af0a2ac5ea76e0bdd91b3019a2b21e24c4f5990ce47582e73f0a2070d40deb12,group44), (0x900000000000000000000000000000000000000000000000000000000000000000,group57), (0xf000000380041200754065f075a492d801200397001800192004bc9bc3d758000000000000000000,group58), (0xb7360880a97c280d80ce1a2fd58191a6e0900983de7187ebc2987d72d5a018000000000024000000,group59), (0xd81e0a02e001800600090019c86dd6d98b225ba12000b8381c2ed9c2d0e0008000480088006003a0,group60), (0x220c8000503a0181764cc040340007400d801500273b8320580010026002400064160014068000,group61), (0x4832000000cd020030000300000000000000000002819027baf040405800780050001e8ad80b8009,group62), (0x3014003a0,group63), (0x40000000000001100000040150380000000018ef280b100000,group64), (0xc0220000000000000000e80f6068000000000000000000000002800064110241c000000000000000,group65), (0x78060b0000000000000000000000000000f0340000000000000000000000000000000000000,group66), (0x8180340000000000000001804414000000000000014000a008120000000000000000,group67), (0xa81600000000000000000000000000000000024000000,group68), (0x3a00000001817041c0303a80300c000000000000000000000241704000000000000000000,group69), (0xb078190000000000000180000000280180e0000000000000000001203034000160,group70), (0x5810098200601a0002e0001600000000000,group71), (0xe7480000000000098000000000000000000000000000000360000080000000000000000000000000,group72), (0x2800000000c180000000000000000000000000000000000000000000000000000000051a1,group73), (0x70062000000000000000000000000000000181e054000000000000000000001e0000000000,group74), (0xb80000000000000000000000000000000000000000000000000000000300000d60000000000,group75), (0x480000000000000000000000f0000000000000000000000000000000080000000000006000000000,group76), (0x4c0004960000000000000000000000000000000000000012000000000000000000000000160000c,group77), (0x1c0000000000000000076d9e1ee11b1ed6518debc2a51d3e500000000000000000000000000000,group78), (0x173575f600100c8000000000000000000000000001e00720,group79), (0x160b0000000000000000000000000000000010003a0d80005800000000,group80), (0x18150000000000000000000000000482a00001100000000000000000000003a003001,group81), (0x3307926e58160001c00000000000000000501700000000000000000000078120000000000,group82), (0x16090000000000000000000000005281c0000400000002a00000000000000000000000000,group83), (0x640900000000000000000000000002c411000150000000000000000000000000,group84), (0x5822000000000000000000000c02e00000070000,group85), (0xb800000360000000000000000000000000000000102000000000000000000000000000,group91), (0x24000000000000000004804000000000000000000000000c05000000000000000000,group92), (0x320000000028020000,group93), (0xb8380d00c0482a00000000000000000000000000000000000080060000005800000000,group94), (0x401900000018000000000000000000000000000000830000050080880000480000000,group95), (0x1e384975ae8406000000000000000000,group96), (0x351028004800000017000000001600000000130000a0000000000e00000000000000,group97), (0x680020000000000000000000000000000000000102200180000000000000001e183800640000000,group98), (0xb83750003600000000000000018000000000000000000000000001528000000000000e,group99), (0x971c00700000000000000000000000000000001b068008000000000,group100), (0x180000000000000000000000c006003400000000000000000000000000000000000000000000000,group101), (0x101940240000000000000681e002600000000000000200000098000000000000020060,group102), (0x1504f4458013aaac222126cd1e75cef526bd182955580120000000000,group103), (0x181b8a78000000053c00000000000000000000000001403800000000000000000000000000005c00,group104), (0xb02009100000000000000000000000d818067b0000000000000000000000,group105), (0x1658000000148000000000000007016005000000000000000000000e0b009e,group106), (0x300000000000000000780000000000000000c0000000000000000000000000000000,group109), (0x1600000000000001400000000000000e00000000000000e0000000000000004800000000,group110), (0xb000000000001e0b808000000003001806000000001a0f004000000e000000080000000000000000,group111), (0x8000000000140000000000600000000360480000000018360700000000058280d00000000070280,group112), (0x4c1200000000040340400000000040000000000000000000e00000000000280c050000000003c00,group113), (0x541c00000000000000000060203200000000000a81a0d000000000000000001d0001d0000000012,group114), (0x3013000000000a0281a0000000002008050000000000c83400400000000001e0000600000000018,group115), (0x4c00000000036058020000000000000000081a0c00000000005c1005c000000004c00010000001a,group116), (0x3400000000360f000000000c0360d000000000481204000000000282c0018000000004410,group117), (0x302c05070000000d0781806400000000141d030000000001410060000000003412001a0,group118), (0xf02609010000000000000000000000000110301b000000480307810,group119), (0xc5a44acc13906100000000000000000000000000000000000000000000000000000000000000000,group128), (0x2b19cb7646a88e00529ef019a0532cdd395d819c29f34e8a958d90617588b2dd55ca30845e14820c,group129), (0x9362b9aa11b9eee88b46943b37e86171e2e9a636cb93cbe3451268de01035952a71fb14f4cae6257,group130), (0x1ddb28648b76fbb786c165c1dcc0e2430d9e6463ab5cc1f0c11b4b127b74129f292c9937b045efc0,group131), (0xc90000001a9e8d7eb154356280d96056acec34e56a006917132a565c63564c96079ec5cec10899f9,group132), (0x80000000000000000000000000000a2c0000123f1263a1ed07e3254f8c688000047c0001ecec406,group133), (0x709b309df5e8afb9bf80080e003c93a6820000000000001800000000000000000000000480002000,group134), (0xf434d2446700e299acd3e901b5f2b513999cf776e4a425a2578ec9a525943475d84398b3a36b1ddc,group135), (0x5ebb0a4470b1cefc647152618add9be2a6225d4b318fc5f76953a2c0766b2ac1b96eb26149a73ea4,group136), (0xc5ea47785222f85c09f7500b51cbdeb6a55d9aa098c50571161f49d61a8cbad4939af7d7078914e8,group137), (0x2eedec2f95dc1324270fa134639ee5dbfb6cd9115bc6fc950b76a4bd84f7f2a99276ddf334fe3e05,group138), (0x4ef694b345ce904ea517b9e17ab90528bce1f74048121325a113bce3f306a32a5c2a08b35d9547e,group139), (0xf5b2e8949bb04b57c91e769a0e49ab91770c3d40856e17234bd66e7b3ea082cd3054cea18b781a0c,group140), (0xddc63d10b37f1dd15da71cba0cf940242c28031e7aaf745e28305ca5b92f3c0fc7624ec1a8924ddd,group141), (0x6ad91bd49deba7439c5908f2b97aafb040d30d29bd0e41b89a091b9f6ce261f33f729cebe9954f83,group142), (0xb48b05b972128422198659267d42edb4d0eaab71ef23323a67d9975b9c78e2a4359bcdb944312845,group143), (0x77758d227da04a814e334f3a893e80a5576414a3279b06716407343a8c607f5072fafe782d6f1d51,group144), (0x7993a1198aaa49e279fe608da94603bef2961ca3c9128948d01922ddea6e997765dc1ce3d8b0a113,group145), (0x2c1742017d943408542ce5d85ddb651c4e7b84678b7c6e8fa9b7a073783595018e23082bb6cbae12,group146), (0x341f72ca22c4f99c3576be1c9ae223c00b4699f9206059da32881d3a5271637c9d4134ad8283b834,group147), (0xaf603ef88791f6d0268ada1943e9646267b6350738da07b5d45b666d251557b9843f845fad8f5573,group148), (0x92803051141b85046a480e67619b16eb57589f21adf88c8f229002767033e09c3d165268aeac83a9,group149), (0x49a3e1d2b1a8176a673ecbc291b61e9f663ce9cb323a21da1cd6da54de737e31ae964e82d22439c1,group150), (0x900203af8741756018823ec764e2b9cc1245bd9c9e36a4105e49b3cf7760506a74519852dcd3,group151), (0x70c007555e440219ae02163336f9c3a303acdd55057961852e412a674804705df2b13ceafdcf1be,group152), (0x4975971d8d6dc1703b95e5877ea64dddf9b0c17cdf9f0f5bab1eab94963b526b95cd608c3d69d0ad,group153), (0x92274b4d4daa2b67094f1dd8781f6b965b6e888bb7c17bd140ee7d58323afb9866e629ce18cceef,group154), (0xa767748d156513e69bc34dba234e74ea3ddc2e3e8123a20828a7740eedcb4b2ebe795dbe645f3379,group155), (0xf6050b12e0ca7a8b8a8f58da0c3306878f34476d826cadabb7f34946e4624bc8bb40aa51552b615a,group156), (0x8671ae4cae2f9e412cb1d588f230d992f6a343016e2218b0ce480cb07661da8b72c38b719a418ee8,group157), (0x16f92c6a7a136e8f6ac1aa1222ce9d16536555ccb3a867efc13761aa1b101e64a6a213067ae319cb,group158), (0x90b7485b620e783ce90635938cf6028c068c99f539a08e183255455c9d2728c6e5a2acadbb90548c,group159), (0xdf45ca0dabed6731247c50e4cf5e1a5748775d18503262ba78a739b2eaba14f40ea429b485a7c3d0,group160), (0xbfa38b2b318a98cd830ca62ec6f6a264b9c5d79589cf55cccb8ed717caa77000fb010c04d63b3ea1,group161), (0x63d51aa5d33a56b4e8f56ae2f30dac1c072a44f36a88fa4eb43b167702a8eaa94503c5f22006ac6a,group162), (0x50d6c1c6235d96f0c90494e08c79bd54089a79d61e1672d1ea2a2c4e3823cb5cdeeefeda98eb6afd,group163), (0x4e3a2124b724ccba8834a2de51b548309a4bcd426dd583341036a943a4587213b5ade861c49995a5,group164), (0x383686917ed604b88937dc107d93b04c0759a8bef5c1e54a15b01539818302aa5a8ed581e4aeaa21,group165), (0x36ba68cea9574507eb283f5f62de6de69d5cf7b9133d4f000588a59f7ac228196756cba32e354d2d,group166), (0x52dccde93748dcd72b0cd1c4576c79ad9116971c1cb5c67502d7a05189eaa8514df0449b9c6f282e,group167), (0xbd07904823992f4eb8111e04b809910a141f58de28490ca81e650a4c65687e463adecb046c089e28,group168), (0x188118cc2d8f4611687b963d253811210f80e5b47ad1e002cf6a0bdd107132b9bc36058f9f607040,group169), (0x44aaf52449400724d393bf766592df13aed85e1fe,group170), (0xd8c00000000000000d71028000000000000000000000000000000000000000000000000000000000,group176), (0x4115982dc1939c3f4691b2b1b46a9b8bfbcd19a2d8e89b62e306fd3000568d699c775e0746048f60,group177), (0x6d4f95b0e6b70af250aa7ca088d83a141743862a7e4cf478871a82dc6592eca4601c3797106db433,group178), (0xd5248173a6b1f44aa1fcd878a228391f0387e94f0ed030b8e86c302e72ce0e7d398c9b76b0ce0306,group179)] (partial_zero s) (by decide +kernel)
private noncomputable def subtotal1628Part1Value : ℕ := Short.expand stream stride subtotal1628Part1Short
private theorem subtotal1628Part1Correct : Good s subtotal1628Part1Value :=
  Short.verify (d:=stride) hs stream_ok subtotal1628Part1Value [(0x94c5002ae9920979a0dd61b562532b64e05f5387784c3e86fa1e1e676d829533d540aa3dee9e6ce1,group180), (0x1a1ccb511ab47be106052039e36acb4004d9798ac6990625a366e2ba5a956722ef6e6ee7067c0d1e,group181), (0x4d2da3d2dd0d47e22630315dcd4eb1dc671105e8e5bb1688421c486cd1b1cbc7b28bde837c5c44b3,group182), (0x10b944da2ce21674e13004a130571cbf466f79cc29eb413d55d9d4aa8da456c6220a7778ada99d54,group183), (0x81c6b436cf9709768537352084280282d88f4609c2546200c18c1350c2424eee170d5add38590aab,group184), (0x7c2d3f156a754f546362c6621ceac578e2b01a1a46dd0583639d64499d2d5866c3e02a1652219800,group185), (0x668de1da52e05e6e5c886e531a5e334e10b7a8503575c54667dde8528f60c4ca2d5c01f38f4a2451,group186), (0xbe20b5e8d7a6f9d42f852ac790d7529066d69f9df547dbdc00306b553e7d76ae618f7993e88a6670,group187), (0x78b49e7447692a95c2e145471ae719e5bc6349e6c5f6f28e0894a9457714b87e63f59c974b874a9,group188), (0x313b396a2f74e35d9289d37b3a529ca5d132743219db946ef81d8ab485de83f909cf3d40c5b98d08,group189), (0x6e9279c4573b14a1b0f7d9ade8d46a2043794eebf75288039e91a51ee685702cccb20ab2ab8c1074,group190), (0xc3a8bd583dd1961e49b800a454cf077f2fe6ac9419778d461c989db10c7e48b29f5898130f5dc5fb,group191), (0x4e4cf18144a17963d14738ea30f9170ac10de1afde9f1a2a9882df696d2cd9537dcc46d2e9ab5193,group192), (0x7801800046ddc13cb4181ade18cec105c0c0080c07058f42c0580e0c946d782e0a0220001a0c1e00,group193), (0x6004f05ddb6702a0296ee65acb032423944f1a40ece71a82240240e7bc4326c0e033429b0100100f,group194), (0x4d70888e1be65ac598f89592cde37d0705345a17480ad00000885830014003b20001ed82c37d5abe,group195), (0xd44f5af1b025e271dbd2e19276a3a880d2b32959deca6f4ea3924c6556d17522ce0f4214a29c855c,group196), (0x857586ece6762ee0a0c29f0b0ba60bb57782cf81318fe9e89841f4f0bf22b566ac87a771a2b6396b,group197), (0x90a5d615aebe2d140fce71e0a5648332f376dcdc43ef99ec2869fbb843831125a6d96646ba9961e9,group198), (0x1f499f222d2ca638591b2aa0644388d567496717ec979b3b930fbd0bc9e23be66b4994bafa6beda6,group199), (0x38588a4cb0f1ba1bdb4e8c861e4cf45d4322ba0e574815f97bcf2b56a05af6eca9e768c050d49c62,group200), (0x180009a3cae4508ccd964eaa11bbb98a708b3542f6153b4e479f6ba0bb78d7074e5d0a0b01ce9e,group201), (0x2001900180036613bed7aeeb3ad015024e0c1c0f0141106d005e01d00404001a00701d0180b04406,group202), (0x5719e00a41e817ded40a01f4078282000b63ac17c82e00b00081c00f6c00500c09f0f4702c020300,group203), (0xb8011da4fc5c006bef2de001e0020005e60002a0002dd00040003409820106808800040008001cc4,group204), (0x1e00280098008002eb002a0014004820304c11700110032c7dcc002000d8004978cb7784003c00,group205), (0xb4b075edba8028215e12e02366014ba5cbb06afd4b617a012f9133e1dee206ecf7f8c0441140067a,group206), (0xf701056f2179c9cb3925d13273582a9181a9b77a4c403e4e021409c56000c3ba5b00591592d33c02,group207), (0x23c6b85730f7c0cf50600ec0328097ac3a5e9a0b8f4367705b136fe444e00ae007491a4c7204590,group208)] (partial_zero s) (by decide +kernel)
lemma p1628 : Good s v1628 := Short.verify (d:=stride) hs stream_ok v1628 [] (Packet.add 1 subtotal1628Part0Correct (Packet.add 1 subtotal1628Part1Correct (Packet.add 12 q11748 (Packet.add 17 q11749 (Packet.add 27 q11750 (Packet.add 15 q11751 (Packet.add 5 q11752 (Packet.add 10 q11753 (Packet.add 9 q11754 (Packet.add 9 q11755 (Packet.add 7 q11756 (Packet.add 15 q11757 (Packet.add 8 q11758 (Packet.add 29 q11759 (Packet.add 3 q11760 (partial_zero s)))))))))))))))) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
