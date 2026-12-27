module
public import FirstSliceBulk019M00092
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell11534 : ℕ := by
  run_tac
    let w := short (thin 10 0x26ac01adaa0e59043318a84d4170d0dd61a66ac2ab1786966f00d2d601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9907 : ℕ := Short.expand stream stride rawCell11534
noncomputable def rawCell11535 : ℕ := by
  run_tac
    let w := short (thin 10 0x258001ab820e800432b2084d01f0d2c4e1a1bac2b4f186962f00acde01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9908 : ℕ := Short.expand stream stride rawCell11535
noncomputable def rawCell11536 : ℕ := by
  run_tac
    let w := short (thin 28 0x2950113620166a00e4b00099ab024b87ad57a7551f1eaf23ed70ae08356d50d1e8ea7a0340b48280a0010b2c820d8c541b46386101f0ba82e0f589c1237584d9ab09c46e1b54fc270d58529e302ac5e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9909 : ℕ := Short.expand stream stride rawCell11536
noncomputable def rawCell11537 : ℕ := by
  run_tac
    let w := short (thin 40 0xa996136202a6a00c4b00179ab01473681d70f593006bd5f2d46bd3ac97c754af86b2a10430b768365650cce82023e3d7c47dabd5c10b2daa103d1d474068369050c40020859041b18a8768c703253e034c6c0c80f8494170bb586093fbc36d3b8086eb0133560b88dc02a9f80e1ab05d3c601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9910 : ℕ := Short.expand stream stride rawCell11537
noncomputable def rawCell11538 : ℕ := by
  run_tac
    let w := short (thin 10 0x26a00191f6aea0343348284e5ff0d2ec61a5e3c2b11b86953f00c35601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9911 : ℕ := Short.expand stream stride rawCell11538
noncomputable def rawCell11539 : ℕ := by
  run_tac
    let w := short (thin 35 0x52a00a6a80e4d88049a80372c005a6ac069cda155c3d54c01aa97a75ad0821895940b3a0808f8f5991f6a9570430b6a844f475a501a02a4141900081964105c62a0ba31c0f2ff861ac30d9fde1369dc28bb186178f08ac4e0e1bac16cd582e2370e2a7e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9912 : ℕ := Short.expand stream stride rawCell11539
noncomputable def rawCell11540 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6400)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9913 : ℕ := Short.expand stream stride rawCell11540
noncomputable def rawCell11541 : ℕ := by
  run_tac
    let w := short (thin 10 0x26c4019f1eae570432b6a84d7870d4dd61a990c2ab138686eb00b35601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9914 : ℕ := Short.expand stream stride rawCell11541
noncomputable def rawCell11542 : ℕ := by
  run_tac
    let w := short (thin 10 0x26a801d0820e9594333a084dfe30d253e1a4c6c2ad61868fef00b4ee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9915 : ℕ := Short.expand stream stride rawCell11542
noncomputable def rawCell11543 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9916 : ℕ := Short.expand stream stride rawCell11543
noncomputable def rawCell11544 : ℕ := by
  run_tac
    let w := short (thin 10 0x291001b2120e5a343307884d34b0d0a1e1a646c2a9bd86943300cf0601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9917 : ℕ := Short.expand stream stride rawCell11544
noncomputable def rawCell11545 : ℕ := by
  run_tac
    let w := short (thin 10 0x25b801af020e7e4432b4684cdab0d26861a143c2b37b86937b00a86601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9918 : ℕ := Short.expand stream stride rawCell11545
noncomputable def rawCell11546 : ℕ := by
  run_tac
    let w := short (thin 28 0x2c101151c016a440e4b7009a44024b53ad520f551d3eaf26cd70bc08359090d1e96a79d240b4d4809f910b2d1a0d83c41b35f860dab0ba6960f4d0c1228784d91b09c3b61b563c270e18526f702a6f601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9919 : ℕ := Short.expand stream stride rawCell11546
noncomputable def rawCell11547 : ℕ := by
  run_tac
    let w := short (thin 40 0x6496151c02aa440c4b7017a440146d881d6a759160ebd477d46907ac8d1f54a086b2a28430b4c8364710cccea023a7d7c4d9abd7810b3212103d2d473a48369a90c3f22085a341b0788766bf0321b603448c0c6d584934b0baeee09393c36b8980850f0132360b876c02ac780e1c305cdee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9920 : ℕ := Short.expand stream stride rawCell11547
noncomputable def rawCell11548 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a44019366ae9d24334d484c06d5d3f5e1a807c2b0ed86958f00c38601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9921 : ℕ := Short.expand stream stride rawCell11548
noncomputable def rawCell11549 : ℕ := by
  run_tac
    let w := short (thin 35 0x58200a7300e547004a910372dc05a910069b62155a9d54583aa920f5ad1421891c40b33a808e9f599366a95e0430c84844f4b5a4e9202a6a418fc881968d05c1e20b9afc0e036ae17770d9c9e135c4c28fd786201f08a6860e143c16c8d82e1db0e2b1e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9922 : ℕ := Short.expand stream stride rawCell11549
noncomputable def rawCell11550 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6425)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9923 : ℕ := Short.expand stream stride rawCell11550
noncomputable def rawCell11551 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a38019d3eae5e0432c8484dea30d0202ba05156a9a186850f00b23601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9924 : ℕ := Short.expand stream stride rawCell11551
noncomputable def rawCell11552 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6428)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9925 : ℕ := Short.expand stream stride rawCell11552
noncomputable def rawCell11553 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6430)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9926 : ℕ := Short.expand stream stride rawCell11553
noncomputable def rawCell11554 : ℕ := by
  run_tac
    let w := short (thin 10 0x273001d1420e91c43333a84db730d21b61a448c2abbb868e4f00ae2601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9927 : ℕ := Short.expand stream stride rawCell11554
noncomputable def rawCell11555 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6446)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9928 : ℕ := Short.expand stream stride rawCell11555
noncomputable def rawCell11556 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6448)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9929 : ℕ := Short.expand stream stride rawCell11556
noncomputable def rawCell11557 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6450)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9930 : ℕ := Short.expand stream stride rawCell11557
noncomputable def rawCell11558 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6452)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9931 : ℕ := Short.expand stream stride rawCell11558
noncomputable def rawCell11559 : ℕ := by
  run_tac
    let w := short (thin 10 0x25651b1c6ae485d72b7dacdded5d3c7aba78e56b272ae9f5150c9b2a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9932 : ℕ := Short.expand stream stride rawCell11559
noncomputable def rawCell11560 : ℕ := by
  run_tac
    let w := short (thin 10 0x17651ce620e9b143229baccd955d37fe1a47756a28eae850950b65aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9933 : ℕ := Short.expand stream stride rawCell11560
noncomputable def rawCell11561 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b0001cc8a0e0ecd7336284c2b95d08e2ba6ffc2acacae851d508a12a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9934 : ℕ := Short.expand stream stride rawCell11561
noncomputable def rawCell11562 : ℕ := by
  run_tac
    let w := short (thin 28 0x5420100dd2942b65e56000905d96527fad5f9f55319eaf5d2d713228367310d3686a74dfd4a9dda883b35b4d8a0d14dd5af36ae02b95b9b2aaf11c552dff84d1dd59b56abb507566d82ad1959528a3aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9935 : ℕ := Short.expand stream stride rawCell11562
noncomputable def rawCell11563 : ℕ := by
  run_tac
    let w := short (thin 40 0x9b9600dd2a82b65c56001705d95516081e4ff592edebd74bd46fcfac970f54af9eb247cd714f0834ac75c959ea2633d7cba5abe6450b4e62106d0d469bfab53bb5c0766a89b141a29baf5e6d531d0aa339554c15cac8d955b9eb2a9037576774a89bff0123baab6ad542a0ea8db0555b2b2a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9936 : ℕ := Short.expand stream stride rawCell11563
noncomputable def rawCell11564 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b651ae96ae4dfd729ddacd9f15d2812ba4fa56ad5aae941d50b60aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9937 : ℕ := Short.expand stream stride rawCell11564
noncomputable def rawCell11565 : ℕ := by
  run_tac
    let w := short (thin 35 0xa840081265e0374a40ad97758005817656c5821593fd54bb7aa9f9f5aa3e6b82b1d4a567a898cf59ae96a9991431398845b435a26fea24eed581d9a9a6c5058a6eab79b54ecf8ae0f595d81bab33ba568a04ae13e95888e2ae6ffc168eeaadab55e283aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9938 : ℕ := Short.expand stream stride rawCell11565
noncomputable def rawCell11566 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ba51b19eae99143339884d3d55d353aba68e56a238ae9bff00a3baa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9939 : ℕ := Short.expand stream stride rawCell11566
noncomputable def rawCell11567 : ℕ := by
  run_tac
    let w := short (thin 10 0x12651a3e6ae2b1d72567acd5dd5d1d0aba39556a7acae80dd509dd2a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9940 : ℕ := Short.expand stream stride rawCell11567
noncomputable def rawCell11568 : ℕ := by
  run_tac
    let w := short (thin 10 0x1efc018b794e3122b312054eaeaad039e1a452c2a95186930b00d3e601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9941 : ℕ := Short.expand stream stride rawCell11568
noncomputable def rawCell11569 : ℕ := by
  run_tac
    let w := short (thin 10 0x180001c45cae3432b262454dc26ad011e1a073c2a9358692a300a61601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9942 : ℕ := Short.expand stream stride rawCell11569
noncomputable def rawCell11570 : ℕ := by
  run_tac
    let w := short (thin 10 0x182001c574ae3cf2b268654dc02ad02de1a023c2a9d586926b00a54601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9943 : ℕ := Short.expand stream stride rawCell11570
noncomputable def rawCell11571 : ℕ := by
  run_tac
    let w := short (thin 10 0x17d401c37cae32c2b279e54dc0aad02e61a05bc2a9318693ab00a4d601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9944 : ℕ := Short.expand stream stride rawCell11571
noncomputable def rawCell11572 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cec018b314e8092b265854e9eaad20761a05cc2b3d186926300a75601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9945 : ℕ := Short.expand stream stride rawCell11572
noncomputable def rawCell11573 : ℕ := by
  run_tac
    let w := short (thin 28 0x1c7010ad00155e00e39d8095f5024d8f2d5dae5507a14f7b69702cc5361be5d0c194717728b0cb28a024ab19614d3cf29b5015629eaabb8154f40ec120b984c16f09a1ce1b040c260e98527a302a4c601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9946 : ℕ := Short.expand stream stride rawCell11573
noncomputable def rawCell11574 : ℕ := by
  run_tac
    let w := short (thin 40 0x518020ad00295e00c39d8175f501413a51db1e5936bcbd6d5946ed72c81e4a4be64b2774970e9b2b4388acc14ca20f42bcf6d2bc598ab437cb01832862ee5361965c40494832c29a79e576a02a3530d436eda8d4f5549c0aab9fa609038c360d38081730102de0b439c0208180c1d305cf4601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9947 : ℕ := Short.expand stream stride rawCell11574
noncomputable def rawCell11575 : ℕ := by
  run_tac
    let w := short (thin 10 0x166401bd0cae8939722d254ea5ead370d5aacaaaa07986813b00a1c601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9948 : ℕ := Short.expand stream stride rawCell11575
noncomputable def rawCell11576 : ℕ := by
  run_tac
    let w := short (thin 10 0x121c01a4ccae8a89731272cdb56ad35ed5a6e1aaa0e98680f300827601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9949 : ℕ := Short.expand stream stride rawCell11576
noncomputable def rawCell11577 : ℕ := by
  run_tac
    let w := short (thin 10 0x118801a644ae8659731512cdb5aad36ed5a6bdaaa0818681d30081e601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9950 : ℕ := Short.expand stream stride rawCell11577
noncomputable def rawCell11578 : ℕ := by
  run_tac
    let w := short (thin 10 0x15e001bdb4ae1772b30cb2cea42ad551d5a6ddaaa8738681030083a601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9951 : ℕ := Short.expand stream stride rawCell11578
noncomputable def rawCell11579 : ℕ := by
  run_tac
    let w := short (thin 28 0xf801084e0156c80e2bc0094620247332d6282553facaf87d970f6d2b53225d21514718328b1792885dcab432cad8a895abd7562a42abb6b54faa3a92dbb54daf6a99f261bac5aa604b8510e702820601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9952 : ℕ := Short.expand stream stride rawCell11579
noncomputable def rawCell11580 : ℕ := by
  run_tac
    let w := short (thin 40 0x3d102084e0296c80c2bc017462014d0529ce66591e5cbd40f9471412c9dae54a6d4b23a2970ecd2b5d365ca29ca27f597d0fb2bdeda5b2644b042a2863065362f25c0bb94886595b1512f57aea3322d43207a8d521549b5aabd3d549702ab6e01509b76a135ed4b3e4c0358b50c09705a1ce01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9953 : ℕ := Short.expand stream stride rawCell11580
noncomputable def rawCell11581 : ℕ := by
  run_tac
    let w := short (thin 10 0x161401c794ae85997229854ea92ad34cd5aa7faaa04b86807f009fc601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9954 : ℕ := Short.expand stream stride rawCell11581
noncomputable def rawCell11582 : ℕ := by
  run_tac
    let w := short (thin 10 0x133401ab94ae8bc9730b32cdb3aad36555a699aab58b5680970080fe01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9955 : ℕ := Short.expand stream stride rawCell11582
noncomputable def rawCell11583 : ℕ := by
  run_tac
    let w := short (thin 10 0x16c801c3ecae1832b31792ce9cead00261a6caaaa7c986ab16a0812e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9956 : ℕ := Short.expand stream stride rawCell11583
noncomputable def rawCell11584 : ℕ := by
  run_tac
    let w := short (thin 28 0xff0109320157f00e2d90094cd024bbd2d4ae0a506794f1742b10fb2b55ca5d2cd14742a28a0d250860cab45e4ad85995ac575629ceabb6754f004c12d9554da66a9a0061b043c260eb850f9302d62d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9957 : ℕ := Short.expand stream stride rawCell11584
noncomputable def rawCell11585 : ℕ := by
  run_tac
    let w := short (thin 40 0x4050209320297f00c2d90174cd0151a729d77a591f44bd69994657054a28254aec4b249c9711652b5d9a5ca6b4a20cf2bc2e853e1f65b2b94b059a2868545341a4ac0c19488bc95b0b32f58aea3316d431e9a8d4e7549b3aabd485496d6ab6dab509b2aa134cd4b400c0208780c1d7059f2601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9958 : ℕ := Short.expand stream stride rawCell11585
noncomputable def rawCell11586 : ℕ := by
  run_tac
    let w := short (thin 10 0x1834018e694e0692b255e54c0b30d391d5aabbaaa0878681d700a1d601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9959 : ℕ := Short.expand stream stride rawCell11586
noncomputable def rawCell11587 : ℕ := by
  run_tac
    let w := short (thin 10 0x17f0018ba14e42a2b20d254e9eead54e55a723aaa80186810f0083ae01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9960 : ℕ := Short.expand stream stride rawCell11587
noncomputable def rawCell11588 : ℕ := by
  run_tac
    let w := short (thin 28 0x182010bba015dcc0e2fe00960d0254772d5db4a540f14f80a2b02e8534734ad09ba0759a28ab545090a8ab03494d2af29b44f5629eeab81660fa9ca92e4754eaeea9a0961b064c2687f85100302821e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9961 : ℕ := Short.expand stream stride rawCell11588
noncomputable def rawCell11589 : ℕ := by
  run_tac
    let w := short (thin 40 0x59b020bba029dcc0c2fe01760d01426051e8ee594ff4bd344286eda548ae0a497f9520612b099a5362ca5cced4a281e2bd01453c5d0ab0e6950137406b345356a8ac21514806929a55e57689ea331d54369ea8d4f75480b30bd39d496ceab7549509c8ea155dd4b412c020c980d0ff05a00601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9962 : ℕ := Short.expand stream stride rawCell11589
noncomputable def rawCell11590 : ℕ := by
  run_tac
    let w := short (thin 35 0x3040096b40e2ee804773036bf805983406898155a3b9553fd2a9db4aa8309588b294b3b528a078a9c051491742b039a5444dd0a2cd1425aa2988545181a4a595794ba27a8ea898629ceadb67553aa4aa82d78605e308d4e54e723a9757752d04b0e032601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9963 : ℕ := Short.expand stream stride rawCell11590
noncomputable def rawCell11591 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5764)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9964 : ℕ := Short.expand stream stride rawCell11591
noncomputable def rawCell11592 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9965 : ℕ := Short.expand stream stride rawCell11592
noncomputable def rawCell11593 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9966 : ℕ := Short.expand stream stride rawCell11593
noncomputable def rawCell11594 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4144)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9967 : ℕ := Short.expand stream stride rawCell11594
noncomputable def rawCell11595 : ℕ := by
  run_tac
    let w := short (thin 10 0x15a40187e94e88b9722de54d9caad02861a402c2a0478681cf00a29601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9968 : ℕ := Short.expand stream stride rawCell11595
noncomputable def rawCell11596 : ℕ := by
  run_tac
    let w := short (thin 10 0x11dc01c26cae8ae9731172cc83ead00661a050c2a0b786808f00839e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9969 : ℕ := Short.expand stream stride rawCell11596
noncomputable def rawCell11597 : ℕ := by
  run_tac
    let w := short (thin 10 0x11c001c03cae86f97315d2cc81ead02261a00cc2a0b986816f00811e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9970 : ℕ := Short.expand stream stride rawCell11597
noncomputable def rawCell11598 : ℕ := by
  run_tac
    let w := short (thin 28 0xf5010a9c01509c0e2b40094700246b72d503e550b414f7f59701e853601e5d43eca77b694a991288598ab437cad8ae95b457561916ab903d4f3f1c1208984c03309d51d5b6ddaa6d7b55103b0282e601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9971 : ℕ := Short.expand stream stride rawCell11598
noncomputable def rawCell11599 : ℕ := by
  run_tac
    let w := short (thin 40 0x3ef020a9c02909c0c2b4017470014b8929cd6e5920acbd71094681f2c9b5654a47cb270e9707452b5dd25ca25ca21682bcfeb2bc3d0ab403cb087d946f6d2b53225c0b314886f95b15d2f68aea353e5436b3a8cc8b54881eabd30d496edab6db95081130100660baa3a82dbb50daf6a5a07601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9972 : ℕ := Short.expand stream stride rawCell11599
noncomputable def rawCell11600 : ℕ := by
  run_tac
    let w := short (thin 10 0x10dc01c7b4ae499972f432cd956ad35555aa83aaad7b569b86a0d65541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9973 : ℕ := Short.expand stream stride rawCell11600
noncomputable def rawCell11601 : ℕ := by
  run_tac
    let w := short (thin 10 0xce001a9c4ae4c89729332cc7a6ad36bd5a6aaaaadbb569af6a0b70d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9974 : ℕ := Short.expand stream stride rawCell11601
noncomputable def rawCell11602 : ℕ := by
  run_tac
    let w := short (thin 10 0x109c01bfacae7b69729912cd8b6ad54c55a6d7aab547569b76a0b5ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9975 : ℕ := Short.expand stream stride rawCell11602
noncomputable def rawCell11603 : ℕ := by
  run_tac
    let w := short (thin 28 0x600108fe0152640e2138093380243132d5a665506b14f0cf2b0feb2b54e25d0ba14787d94aae5289eda5b2644ad49995ac135618b6ab8f4d4fa98a92daf54daaaa980261b6caaa6d33552a8ea2b6ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9976 : ℕ := Short.expand stream stride rawCell11603
noncomputable def rawCell11604 : ℕ := by
  run_tac
    let w := short (thin 40 0x2a70208fe0292640c2138173380147d929c626590e64bd624946d332c903e5491a4b247e9709392b4e8a5c8e3ca20d62bc19e53dfd65b29c4b01742870fb2b55ca5c3db4a84c895a9332f5826a3314543221a8cc5b5487a6abb22d49207ab641f509b5ea135554b004c02d9550da66a5d51d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9977 : ℕ := Short.expand stream stride rawCell11604
noncomputable def rawCell11605 : ℕ := by
  run_tac
    let w := short (thin 10 0x12b40188b14e5729731e52cda7aad371d5aaadaaad95569a66a0d3fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9978 : ℕ := Short.expand stream stride rawCell11605
noncomputable def rawCell11606 : ℕ := by
  run_tac
    let w := short (thin 10 0x12640186794e87d972ae52cd8eaad543d5a6e3aaa009869b2aa0b4cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9979 : ℕ := Short.expand stream stride rawCell11606
noncomputable def rawCell11607 : ℕ := by
  run_tac
    let w := short (thin 28 0xe8010ba40157740e24c8094ad0247552d4d10a53e894f81e2b019e534458ad40514717428a39a50a1f65b2b94ad8f295b4235618eaabb4f54fa87a92dc754eab6a9d4e55b723aa757755001302b65541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9980 : ℕ := Short.expand stream stride rawCell11607
noncomputable def rawCell11608 : ℕ := by
  run_tac
    let w := short (thin 40 0x474020ba40297740c24c8174ad014c8329ceaa592e3cbd334286688549a6654b64cb20542b00c25352725caa8ca27d12bd03c53c33cab08b15080a2862e8534734ac43eca857295b1e52f6846a3324d43673a8cc75549a7aabb16d491e9ab6cab509b8ea1556d4ba9ca82e4750eaeea5802601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9981 : ℕ := Short.expand stream stride rawCell11608
noncomputable def rawCell11609 : ℕ := by
  run_tac
    let w := short (thin 10 0x177401c0f14e1742b239a54c4ab0d0ace1a15ac2b539569c8ea0d5dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9982 : ℕ := Short.expand stream stride rawCell11609
noncomputable def rawCell11610 : ℕ := by
  run_tac
    let w := short (thin 35 0x1d00091580e2e90045dd0369320592b406b20cb53aa954b8f2a8d10aa82a15849c94aaa3289f44a9c0f1490cf2b022c546028aa0ba1421cd2990fb2995ca55c794aba11a8e2558618b6ad8f4d53655aa82b386056b08d43d4e6e3a9755b52ea72ae391d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9983 : ℕ := Short.expand stream stride rawCell11610
noncomputable def rawCell11611 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5776)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9984 : ℕ := Short.expand stream stride rawCell11611
noncomputable def rawCell11612 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9985 : ℕ := Short.expand stream stride rawCell11612
noncomputable def rawCell11613 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4145)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9986 : ℕ := Short.expand stream stride rawCell11613
noncomputable def rawCell11614 : ℕ := by
  run_tac
    let w := short (thin 10 0x15e40195314e84d9721fa54d9aead01061a427c2a01986814300a01601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9987 : ℕ := Short.expand stream stride rawCell11614
noncomputable def rawCell11615 : ℕ := by
  run_tac
    let w := short (thin 10 0x11b801c804ae80797309b2cc886ad560d5a020c2a08986803300828601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9988 : ℕ := Short.expand stream stride rawCell11615
noncomputable def rawCell11616 : ℕ := by
  run_tac
    let w := short (thin 10 0x1538018b414e0f42b300f2cd8a2ad20ee1aac1aaa7e386811300806601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9989 : ℕ := Short.expand stream stride rawCell11616
noncomputable def rawCell11617 : ℕ := by
  run_tac
    let w := short (thin 28 0xe6010b8a0151fc0e2a700946e0246912d58925529994f0d62b02d05364025d0679477f594aa712883d0ab403cad84d95b4975618a2ab910d4f41dc1358354c08309d4c55b6d7aa6d55550fc702822601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9990 : ℕ := Short.expand stream stride rawCell11617
noncomputable def rawCell11618 : ℕ := by
  run_tac
    let w := short (thin 40 0x3d8020b8a0291fc0c2a701746e014d1529cd22591e4cbd9d1946c492c9c4254a4b4b28cc9708fd2b5c3a5ca134a25332bc1ac53c5a0ab4804b00cf286feb2b54e25c07a14880795b09b2f692ea3548d436c7a8cc51548886abd3e5496b3ab6ded50ab06a101060ba98a82daf50daaaa59f8e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9991 : ℕ := Short.expand stream stride rawCell11618
noncomputable def rawCell11619 : ℕ := by
  run_tac
    let w := short (thin 10 0x12ec0188014e5389731ed2cd9cead378d5a010c2adaf569aaaa0d41d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9992 : ℕ := Short.expand stream stride rawCell11619
noncomputable def rawCell11620 : ℕ := by
  run_tac
    let w := short (thin 10 0x11fc0186b14e7f5972a712cd926ad000e1a6f1aab531569b5ea0b55541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9993 : ℕ := Short.expand stream stride rawCell11620
noncomputable def rawCell11621 : ℕ := by
  run_tac
    let w := short (thin 28 0xeb010b980157480e23f8094bb02466f2d4cd0a53d794f7d12b01ac534400ad40f1470cf28a22c509fd65b29c4ad8f695b445561926abb39d4f001c12de354c04309d43d5b6e3aa755b552a62a2b6bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9994 : ℕ := Short.expand stream stride rawCell11621
noncomputable def rawCell11622 : ℕ := by
  run_tac
    let w := short (thin 40 0x472020b980297480c23f8174bb014c2529ccde592fe4bd36328666854989254b25cb20502b00a85351fa5caa74a27af2bcfa253c358ab08015081e28619e534458ac3faca853895b1ed2f688aa33225436ada8cc935499ceabb14549221ab6cd7509bc6a100860ba87a82dc750eab6a5d4c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9995 : ℕ := Short.expand stream stride rawCell11622
noncomputable def rawCell11623 : ℕ := by
  run_tac
    let w := short (thin 10 0x174801be894e0cf2b222c54c3bb0d0b0e1a13dc2b50f569b8ea0d56d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9996 : ℕ := Short.expand stream stride rawCell11623
noncomputable def rawCell11624 : ℕ := by
  run_tac
    let w := short (thin 35 0x1d60091180e2e60045d20368fe0592ec06b094b5337954bf92a8cd0aa82815847e94aa9d289ebca9be89490d62b0200546078aa067942116298feb2994e255c7b4aba22a8e1dd8618a2ad910d5366baa82c38604f708800e0e6f1a9602182ea1eae371d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9997 : ℕ := Short.expand stream stride rawCell11624
noncomputable def rawCell11625 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5776)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9998 : ℕ := Short.expand stream stride rawCell11625
noncomputable def rawCell11626 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9999 : ℕ := Short.expand stream stride rawCell11626
noncomputable def rawCell11627 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10000 : ℕ := Short.expand stream stride rawCell11627
noncomputable def rawCell11628 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10001 : ℕ := Short.expand stream stride rawCell11628
noncomputable def rawCell11629 : ℕ := by
  run_tac
    let w := short (thin 10 0x172401a7c14e90097254c54dab6ad008e1a428c2b58356808300a13e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10002 : ℕ := Short.expand stream stride rawCell11629
noncomputable def rawCell11630 : ℕ := by
  run_tac
    let w := short (thin 10 0x171401a9994e1682b32012cd912ad1f1e1a011c2a83b86ab06a0810601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10003 : ℕ := Short.expand stream stride rawCell11630
noncomputable def rawCell11631 : ℕ := by
  run_tac
    let w := short (thin 28 0x187010e920157300e2e28095c9024c192d4d8ca50a9a0f7af2b0a665353e0ad3e89470d628a2005085a0ab4804ad2a629a767861912abb56d4f3e3c1202384d0a309800e1b6f1aa602185107702d60d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10004 : ℕ := Short.expand stream stride rawCell11631
noncomputable def rawCell11632 : ℕ := by
  run_tac
    let w := short (thin 40 0x564020e920297300c2e28175c901535f29d8325910515d75e2866c654a74654d1c4b24d22b00a05363325cc8b4a215343cf5e53d4ccab27c1507d12861ac534400ac0b414890095a54c574ecf03006e03a8ea8cc89549ab6abd48d496c7ab75175080470121460b001c02de350c04305a0ee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10005 : ℕ := Short.expand stream stride rawCell11632
noncomputable def rawCell11633 : ℕ := by
  run_tac
    let w := short (thin 10 0x173001bd794e0d62b220054c3030d09ae1a132c2a003869bc6a0808601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10006 : ℕ := Short.expand stream stride rawCell11633
noncomputable def rawCell11634 : ℕ := by
  run_tac
    let w := short (thin 35 0x30e0096800e3a48045cc036b8a05972406cd7cb560c954414528d8caaa691588cc94b22d28854d09bd79495332b09f0545f44aa06b1421002982d051a4025595314b3b3c0e181862a46adb63d53a8baa826b8604cb089f1e0e011c1685182c0070e378d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10007 : ℕ := Short.expand stream stride rawCell11634
noncomputable def rawCell11635 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10008 : ℕ := Short.expand stream stride rawCell11635
noncomputable def rawCell11636 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5787)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10009 : ℕ := Short.expand stream stride rawCell11636
noncomputable def rawCell11637 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10010 : ℕ := Short.expand stream stride rawCell11637
noncomputable def rawCell11638 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4147)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10011 : ℕ := Short.expand stream stride rawCell11638
noncomputable def rawCell11639 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d24018a9a0e5332b29f054c4e30d2ca61a572c2a7c786804700a14601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10012 : ℕ := Short.expand stream stride rawCell11639
noncomputable def rawCell11640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5785)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10013 : ℕ := Short.expand stream stride rawCell11640
noncomputable def rawCell11641 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10014 : ℕ := Short.expand stream stride rawCell11641
noncomputable def rawCell11642 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5787)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10015 : ℕ := Short.expand stream stride rawCell11642
noncomputable def rawCell11643 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7787)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10016 : ℕ := Short.expand stream stride rawCell11643
noncomputable def rawCell11644 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4148)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10017 : ℕ := Short.expand stream stride rawCell11644
noncomputable def rawCell11645 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5854)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10018 : ℕ := Short.expand stream stride rawCell11645
noncomputable def rawCell11646 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7788)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10019 : ℕ := Short.expand stream stride rawCell11646
noncomputable def rawCell11647 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4149)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10020 : ℕ := Short.expand stream stride rawCell11647
noncomputable def rawCell11648 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10021 : ℕ := Short.expand stream stride rawCell11648
noncomputable def rawCell11649 : ℕ := by
  run_tac
    let w := short (thin 10 0x15ec01bb3cae8129722b454ea76ad38555a026c2a0ab86816b00a0b601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10022 : ℕ := Short.expand stream stride rawCell11649
noncomputable def rawCell11650 : ℕ := by
  run_tac
    let w := short (thin 10 0x122401a28cae7e29730252cdaa6ad36e55a70aaaa0d38681570082d601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10023 : ℕ := Short.expand stream stride rawCell11650
noncomputable def rawCell11651 : ℕ := by
  run_tac
    let w := short (thin 10 0x119801a25cae829972fc52cdacaad376d5a6dcaaa0718681a70082ae01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10024 : ℕ := Short.expand stream stride rawCell11651
noncomputable def rawCell11652 : ℕ := by
  run_tac
    let w := short (thin 10 0x157c01bba4ae0e22b30532cea9ead530d5a6edaaa7e98680e300834e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10025 : ℕ := Short.expand stream stride rawCell11652
noncomputable def rawCell11653 : ℕ := by
  run_tac
    let w := short (thin 28 0xf201083c0150440e2af8094660246dd2d4f2e553874af3a2970ee92b512e5d3b34a774d94a8a7288388ab414cad7e295b483562a9eabb5954fa61a92ddb54db72a9d3d55b702aa6e01550fd30281c601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10026 : ℕ := Short.expand stream stride rawCell11653
noncomputable def rawCell11654 : ℕ := by
  run_tac
    let w := short (thin 40 0x3d402083c0290440c2af817466014c3d29cdba593694bd4159467972c9b5e54a2acb274a970ea52b4404acbdfca270e97c7452bddd25b225cb0766946e9b2b514e5c07114882995afc52f6906a35405436c8a8d54f549acaaba07e09079c36011809bb6a136e54ba7aa82e0550dc02a59fa601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10027 : ℕ := Short.expand stream stride rawCell11654
noncomputable def rawCell11655 : ℕ := by
  run_tac
    let w := short (thin 10 0x1074019eb4ae471972f132cea7aad107d5a672aaae01569c26a0d5d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10028 : ℕ := Short.expand stream stride rawCell11655
noncomputable def rawCell11656 : ℕ := by
  run_tac
    let w := short (thin 10 0xc68018e3cae4539728e32cdb02ad103d5a20faaae05569c02a0b84d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10029 : ℕ := Short.expand stream stride rawCell11656
noncomputable def rawCell11657 : ℕ := by
  run_tac
    let w := short (thin 10 0x1044019d14ae74d9728a72ce8baad322d5a207aab4f5569c0aa0b80541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10030 : ℕ := Short.expand stream stride rawCell11657
noncomputable def rawCell11658 : ℕ := by
  run_tac
    let w := short (thin 28 0x5e0105c201507c0e20880931a0242e32d4fa25523f4af49c9707452b471e5d4594a776694a9ad289d365b229cad47195ac5d5628baabb6054f645a9240f54c83ea9d4855b6d6aa6dab5529eaa2b81541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10031 : ℕ := Short.expand stream stride rawCell11658
noncomputable def rawCell11659 : ℕ := by
  run_tac
    let w := short (thin 40 0x2970205c202907c0c20881731a01474929c5c6591f0cbd1cc9467d12c8f2e54911cb23a0970e572b5d4a5ca124a247e97c9392bce8a5b0e3cb08b2946ecd2b535a5c3a6ca845395a8e32f58baa32f5d431d2a8d45d549b02abd53d496b2ab6d5350881ea1107d4ba90a82dad50db56a5d3d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10032 : ℕ := Short.expand stream stride rawCell11659
noncomputable def rawCell11660 : ℕ := by
  run_tac
    let w := short (thin 10 0x108401aa8cae4d6972f012cc00b0d0f4d5a655aaadad569b56a0d4bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10033 : ℕ := Short.expand stream stride rawCell11660
noncomputable def rawCell11661 : ℕ := by
  run_tac
    let w := short (thin 10 0x107c01a4e4ae7669729ad2cea12ad316d5a1e9aab521569b5aa0b6ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10034 : ℕ := Short.expand stream stride rawCell11661
noncomputable def rawCell11662 : ℕ := by
  run_tac
    let w := short (thin 28 0xd20108ac0156b40e20f80942102435b2d67fa5502a14f0612b09392b55465d2669478b294b3b5289d9a5b26b4ad78095b43f562a12ab80160f62da923d354d956a9d39d5b6ceaa7549552a42a2b6b541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10035 : ℕ := Short.expand stream stride rawCell11662
noncomputable def rawCell11663 : ℕ := by
  run_tac
    let w := short (thin 40 0x3cc0208ac0296b40c20f81742101472d29c6b6593f34bd5c79473fd2c8fa254a51cb2850970662535cae5cbd4ca20542bc0c253d2725b2a8cb04cd2871652b676a5c3b34a84d695af012f687ea3315d43659a8d50954800b0bd175496c0ab753d5087a6a132ad4ba73a82d9d50ea92a5d48541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10036 : ℕ := Short.expand stream stride rawCell11663
noncomputable def rawCell11664 : ℕ := by
  run_tac
    let w := short (thin 10 0x16b40183094e8b29733b52cceef0d31d55a69eaab4e7569b3aa0d52541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10037 : ℕ := Short.expand stream stride rawCell11664
noncomputable def rawCell11665 : ℕ := by
  run_tac
    let w := short (thin 35 0x1a40095e80e22b0045ad03683e059084069cb4b51ad954fcd2aa7fa5ac284b872b94af53288150a983094949c970aa32c5334aa4594a29da958ecd29935a55bc04aba1fa8e7778628baadb60553a9eaa8c75561a7aa8b16d4e1e9a96cab52e9ceae367541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10038 : ℕ := Short.expand stream stride rawCell11665
noncomputable def rawCell11666 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5798)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10039 : ℕ := Short.expand stream stride rawCell11666
noncomputable def rawCell11667 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5799)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10040 : ℕ := Short.expand stream stride rawCell11667
noncomputable def rawCell11668 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7789)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10041 : ℕ := Short.expand stream stride rawCell11668
noncomputable def rawCell11669 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7790)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10042 : ℕ := Short.expand stream stride rawCell11669
noncomputable def rawCell11670 : ℕ := by
  run_tac
    let w := short (thin 10 0x106c01ba2cae451972ecf2cd87ead37b55aab0aaadb9569c2aa0813601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10043 : ℕ := Short.expand stream stride rawCell11670
noncomputable def rawCell11671 : ℕ := by
  run_tac
    let w := short (thin 10 0xc5c01a134ae44b9728a32cc74aad359d5a6f6aaaddb569b72a0b85541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10044 : ℕ := Short.expand stream stride rawCell11671
noncomputable def rawCell11672 : ℕ := by
  run_tac
    let w := short (thin 10 0x107801b874ae7749728972cd7aead53e55a6b3aab4c3569bb6a0b6e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10045 : ℕ := Short.expand stream stride rawCell11672
noncomputable def rawCell11673 : ℕ := by
  run_tac
    let w := short (thin 28 0x5d01081a014b840e20f0093170242e52d4732554664af47e970e1d2b509a5d24e4a73a294a38f289dd25b225cad45195b4a55617aeab8e954fa7ca92d6754dbdaa9b22d5b207aa641f552986a2b76d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10046 : ℕ := Short.expand stream stride rawCell11673
noncomputable def rawCell11674 : ℕ := by
  run_tac
    let w := short (thin 40 0x29302081a028b840c20f01731701464b29c5ca591f1cbd3c99463992c905654916cb27329707412b5d2a5ca1bca28cc97c8fd2bdc3a5b2134b049c9467452b471e5c3ba4a844b95a8a32f694aa3515d436b4a8cbd754874aabd405496c8ab6d4d509acea137b54b645a8240f50c83ea5d30d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10047 : ℕ := Short.expand stream stride rawCell11674
noncomputable def rawCell11675 : ℕ := by
  run_tac
    let w := short (thin 10 0xc5801aa74ae1c79727ad2cd966ad110d5a66baaa40f56883ea0b39541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10048 : ℕ := Short.expand stream stride rawCell11675
noncomputable def rawCell11676 : ℕ := by
  run_tac
    let w := short (thin 10 0xb8401a3f4ae3a297238f2cd8aead31455a221aaac8b56881ea0907d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10049 : ℕ := Short.expand stream stride rawCell11676
noncomputable def rawCell11677 : ℕ := by
  run_tac
    let w := short (thin 28 0x5701088c0151580e17080931602417b2d571e5502814f0542b08fd2b553a5d03094749c94aaa3288e8a5b0e3cad3d695b42b5618aeabb2cd4f628a9244354d9aea9b16d5b1e9aa6cab551916a2903d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10050 : ℕ := Short.expand stream stride rawCell11677
private noncomputable def wireM93R28S0 : ℕ × ℕ := ⟨(v1061 + ((v1068 + ((v1069 + ((v1070 + ((v1071 + ((v1078 + ((v1079 + ((v1080 + ((v1081 + ((t3760 + ((t3761 + ((t3762 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9913 + ((t9916 + ((t9923 + ((t9925 + ((t9926 + ((t9928 + ((t9929 + ((t9930 + ((t9931 + ((t9967 + ((t9986 + ((t10001 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM93R28S0 : Bundle.Follows s 35184372088832 wireM93R28S0.1 wireM93R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM93R28S1 : ℕ × ℕ := ⟨(t3763 + ((t3764 + ((t3765 + ((t3766 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10011 + ((t10017 + ((t10020 + ((t10021 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM93R28S1 : Bundle.Follows s 35184372088832 wireM93R28S1.1 wireM93R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM93R6S0 : ℕ × ℕ := ⟨(t4939 + ((t6238 + ((t6239 + ((t4951 + ((t6240 + ((t4958 + ((t6242 + ((t4962 + ((t4973 + ((t4974 + ((t6245 + ((t6246 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9964 + ((t9965 + ((t9966 + ((t9984 + ((t9985 + ((t9999 + ((t10000 + ((t10009 + ((t10039 + ((t10040 + ((t10041 + ((t10042 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM93R6S0 : Bundle.Follows s 1024 wireM93R6S0.1 wireM93R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM93R9S0 : ℕ × ℕ := ⟨(t4951 + ((t4957 + ((t6242 + ((t4960 + ((t4961 + ((t4962 + ((t6243 + ((t5022 + ((t6244 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9998 + ((t10008 + ((t10010 + ((t10013 + ((t10014 + ((t10015 + ((t10016 + ((t10018 + ((t10019 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM93R9S0 : Bundle.Follows s 32768 wireM93R9S0.1 wireM93R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

lemma q9907 : Good s t9907 := shift hs t9907 35287484858369 0x9ab0074e500030026170057d7000e0025f200583a001900292700585e001300662b0031a5001a0062e0003202001a00679000320400150066b1003333001a0066c10032ea0001006b800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9908 : Good s t9908 := shift hs t9908 35287484858400 0x9600074e500030025d20057d7000e00286200583a00190025f200585e001300652d0031a5001a0066af003202001a0062e00032040015006b9e003333001a0066b10032ea00010066c10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9909 : Good s t9909 := shift hs t9909 35287484858368 0x2950074e500080009b10057d700050009a80057fa001c00096000583a00090009ab00585e00120030f100323f0015003117003192000a002f11003290000f002d6c0031f400180025d2003202000d002617003204001a002eff0032a90007002a6500321e0005002aa3003248000200286200333300160025f20032ea000d0029270033b6000d006b570016ab001800652d0012d8001700662b00130d000f0066af0017b800090062e00013d100130067900017f600130069b30017f4001b0066750013bb00130069900018260014006b9e00235e00050066b1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9910 : Good s t9910 := shift hs t9910 35287484858368 0xb7500587b00100009b10057d7000a0009a80057fa001800096000583a00170009ab00585e000a0023fd00349f00070030f100323f001200312e0031ac001d0031200031a80003003117003192001200311f0031cd000900311e0031ba0012002a720031a6001800261d0031a5000d0029bb0031db0019002a320031f90002002f11003290001e002d6c0031f4000f0025d200320200160026170032040010002eff0032a90003002a6500321e000d002aa3003248001800286200333300080025f20032ea000d0029270033b6001d006b570016ab00060065cd00127c00030065ec0012fc000600652d0012d8001200662b00130d00170067d6001a5b00090065210015e2001b0067c3001a8900020062e00013d100020067900017f6000b0069b30017f400010066750013bb0003006990001826000b006b9e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9911 : Good s t9911 := shift hs t9911 35287484859392 0x9a80074e50003002d6c0057d7000e002a6500583a0019002aa300585e0013006aa50031a5001a0066fe003202001a00670900320400150069b3003333001a0066750032ea00010069900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9912 : Good s t9912 := shift hs t9912 35287484858368 0x2950074e500020009aa0057e4001c0009b10057d700040009a80057fa001b00096000583a00160009ab00585e000d0023fd00349f00150030f100323f000a00312e0031ac000a0031170031920015002a720031a600180029bb0031db0005002a320031f90002002f110032900013002d6c0031f400090025d200320200180026170032040011002eff0032a90014002a6500321e0002002aa3003248000c00286200333300060025f20032ea000b0029270033b6000b006b570016ab0007006aa50016fc00180067d6001a5b001b0065210015e200130067c3001a8900140066fe00139a001800670900139700110066af0017b8000e0062e00013d1000b0067900017f6000b0069b30017f4001c0066750013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9913 : Good s t9913 := Bundle.recover ready fiveMask_ok wiredM93R28S0 0 (by decide) t9913 p1061 (by decide +kernel) (by decide +kernel)
lemma q9914 : Good s t9914 := shift hs t9914 35287484891136 0x9b10074e50003002f110057d7000e0025d200583a001900261700585e00130067070031a5001a006ae0003202001a006ab600320400150066af003333001a0062e00032ea00010067900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9915 : Good s t9915 := shift hs t9915 35287485906944 0x9aa0074e50003002a720057d7000e0029bb00583a0019002a3200585e001300691e0031a5001a0065cd003202001a0065ec00320400150067d6003333001a0065210032ea00010067c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9916 : Good s t9916 := Bundle.recover ready fiveMask_ok wiredM93R28S0 5 (by decide) t9916 p1068 (by decide +kernel) (by decide +kernel)
lemma q9917 : Good s t9917 := shift hs t9917 35288525045761 0xa440074e500030026a40057d7000e00260500583a001900289e00585e00130065f80031a5001a006269003202001a00676c0032040015006604003333001a0066320032ea0001006b060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9918 : Good s t9918 := shift hs t9918 35288525045792 0x96e0074e500030026420057d7000e00284600583a001900260500585e00130064900031a5001a0065f6003202001a0062690032040015006ae3003333001a0066040032ea00010066320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9919 : Good s t9919 := shift hs t9919 35288525045760 0x2c10074e50008000a8e0057d70005000a910057fa001c00096e00583a0009000a4400585e00120030d700323f0015002fb1003192000a002ed5003290000f002d9a0031f40018002642003202000d0026a4003204001a002f000032a90007002a3400321e0005002acc003248000200284600333300160026050032ea000d00289e0033b6000d006ad50016ab00180064900012d800170065f800130d000f0065f60017b800090062690013d1001300676c0017f6001300699c0017f4001b0066890013bb00130069960018260014006ae300235e0005006604001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9920 : Good s t9920 := shift hs t9920 35288525045760 0xb3000587b0010000a8e0057d7000a000a910057fa001800096e00583a0017000a4400585e000a0023ce00349f00070030d700323f0012002def0031ac001d002fa50031a80003002fb10031920012002e750031cd0009002f3e0031ba0012002a8a0031a600180026080031a5000d00297e0031db00190029ff0031f90002002ed5003290001e002d9a0031f4000f00264200320200160026a40032040010002f000032a90003002a3400321e000d002acc003248001800284600333300080026050032ea000d00289e0033b6001d006ad50016ab000600655c00127c000300656e0012fc00060064900012d800120065f800130d0017006703001a5b00090064b90015e2001b0066ea001a8900020062690013d1000200676c0017f6000b00699c0017f400010066890013bb0003006996001826000b006ae300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9921 : Good s t9921 := shift hs t9921 35288525046784 0xa910074e50003002d9a0057d7000e002a3400583a0019002acc00585e0013006c0c0031a5001a006911003202001a00692d003204001500699c003333001a0066890032ea00010069960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9922 : Good s t9922 := shift hs t9922 35288525045760 0x2c10074e500020009cc0057e4001c000a8e0057d70004000a910057fa001b00096e00583a0016000a4400585e000d0023ce00349f00150030d700323f000a002def0031ac000a002fb10031920015002a8a0031a6001800297e0031db00050029ff0031f90002002ed50032900013002d9a0031f4000900264200320200180026a40032040011002f000032a90014002a3400321e0002002acc003248000c00284600333300060026050032ea000b00289e0033b6000b006ad50016ab0007006c0c0016fc0018006703001a5b001b0064b90015e200130066ea001a89001400691100139a001800692d00139700110065f60017b8000e0062690013d1000b00676c0017f6000b00699c0017f4001c0066890013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9923 : Good s t9923 := Bundle.recover ready fiveMask_ok wiredM93R28S0 10 (by decide) t9923 p1069 (by decide +kernel) (by decide +kernel)
lemma q9924 : Good s t9924 := shift hs t9924 35288525078528 0xa8e0074e50003002ed50057d7000e00264200583a00190026a400585e00130068ce0031a5001a006c31003202001a006c4200320400150065f6003333001a0062690032ea000100676c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9925 : Good s t9925 := Bundle.recover ready fiveMask_ok wiredM93R28S0 15 (by decide) t9925 p1070 (by decide +kernel) (by decide +kernel)
lemma q9926 : Good s t9926 := Bundle.recover ready fiveMask_ok wiredM93R28S0 20 (by decide) t9926 p1071 (by decide +kernel) (by decide +kernel)
lemma q9927 : Good s t9927 := shift hs t9927 35288526094336 0x9cc0074e50003002a8a0057d7000e00297e00583a00190029ff00585e00130068020031a5001a00655c003202001a00656e0032040015006703003333001a0064b90032ea00010066ea0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9928 : Good s t9928 := Bundle.recover ready fiveMask_ok wiredM93R28S0 25 (by decide) t9928 p1078 (by decide +kernel) (by decide +kernel)
lemma q9929 : Good s t9929 := Bundle.recover ready fiveMask_ok wiredM93R28S0 30 (by decide) t9929 p1079 (by decide +kernel) (by decide +kernel)
lemma q9930 : Good s t9930 := Bundle.recover ready fiveMask_ok wiredM93R28S0 35 (by decide) t9930 p1080 (by decide +kernel) (by decide +kernel)
lemma q9931 : Good s t9931 := Bundle.recover ready fiveMask_ok wiredM93R28S0 40 (by decide) t9931 p1081 (by decide +kernel) (by decide +kernel)
lemma q9932 : Good s t9932 := shift hs t9932 35289598787584 0xb610074e500030031660057d7000e002fb300583a00190030ec00585e001300736c0031a5001a007380003202001a00737f003204001500752a003333001a0073c50032ea00010075270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9933 : Good s t9933 := shift hs t9933 35321811042305 0xb290074e50003002a2e0057d7000e002a1300583a0019002c7b00585e0013006f560031a5001a006825003202001a0070680032040015006d38003333001a006d330032ea00010072bc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9934 : Good s t9934 := shift hs t9934 35321811042336 0xac00074e500030029f30057d7000e002c1a00583a0019002a1300585e0013006c9f0031a5001a006d0d003202001a0068250032040015007247003333001a006d380032ea0001006d330033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9935 : Good s t9935 := shift hs t9935 35321811042304 0x5420074e50008000b3a0057d70005000b790057fa001c000ac000583a0009000b2900585e001200346d00323f0015003315003192000a003161003290000f0031000031f400180029f3003202000d002a2e003204001a0031fe0032a9000700300d00321e000500301c0032480002002c1a0033330016002a130032ea000d002c7b0033b6000d00738c0016ab0018006c9f0012d80017006f5600130d000f006d0d0017b800090068250013d100130070680017f6001300729e0017f4001b0070f80013bb00130072b2001826001400724700235e0005006d38001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9936 : Good s t9936 := shift hs t9936 35321811042304 0xb6700587b0010000b3a0057d7000a000b790057fa0018000ac000583a0017000b2900585e000a00291200349f000700346d00323f00120031090031ac001d0032790031a8000300331500319200120030f10031cd00090031210031ba0012002faa0031a60018002ada0031a5000d002ddf0031db0019002de10031f90002003161003290001e0031000031f4000f0029f30032020016002a2e00320400100031fe0032a9000300300d00321e000d00301c0032480018002c1a0033330008002a130032ea000d002c7b0033b6001d00738c0016ab0006006f9200127c0003006f860012fc0006006c9f0012d80012006f5600130d0017006fc7001a5b0009006c280015e2001b006fab001a8900020068250013d100020070680017f6000b00729e0017f400010070f80013bb00030072b2001826000b00724700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9937 : Good s t9937 := shift hs t9937 35321811043328 0xb790074e500030031000057d7000e00300d00583a001900301c00585e001300726d0031a5001a0070f3003202001a0070eb003204001500729e003333001a0070f80032ea00010072b20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9938 : Good s t9938 := shift hs t9938 35321811042304 0x5420074e50002000b150057e4001c000b3a0057d70004000b790057fa001b000ac000583a0016000b2900585e000d00291200349f001500346d00323f000a0031090031ac000a0033150031920015002faa0031a60018002ddf0031db0005002de10031f9000200316100329000130031000031f400090029f30032020018002a2e00320400110031fe0032a9001400300d00321e000200301c003248000c002c1a0033330006002a130032ea000b002c7b0033b6000b00738c0016ab000700726d0016fc0018006fc7001a5b001b006c280015e20013006fab001a8900140070f300139a00180070eb0013970011006d0d0017b8000e0068250013d1000b0070680017f6000b00729e0017f4001c0070f80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9939 : Good s t9939 := shift hs t9939 35321811075072 0xb3a0074e500030031610057d7000e0029f300583a0019002a2e00585e00130070e60031a5001a007298003202001a00727f0032040015006d0d003333001a0068250032ea00010070680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9940 : Good s t9940 := shift hs t9940 35321812090880 0xb150074e50003002faa0057d7000e002ddf00583a0019002de100585e00130071680031a5001a006f92003202001a006f860032040015006fc7003333001a006c280032ea0001006fab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9941 : Good s t9941 := shift hs t9941 36283883716612 0x7bf0074e500030017060057d7000e0018a900583a0019001e2700585e00130061150031a5001a006199003202001a00657800320400150065ce003333001a0065e80032ea0001006ba20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9942 : Good s t9942 := shift hs t9942 36283883716643 0x6000074e500030013570057d7000e0018da00583a00190018a900585e0013005d640031a5001a006149003202001a00619900320400150065c0003333001a0065ce0032ea00010065e80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9943 : Good s t9943 := shift hs t9943 36283883716674 0x6080074e5000300137a0057d7000e00196600583a00190018da00585e0013005d5b0031a5001a006181003202001a0061490032040015006610003333001a0065c00032ea00010065ce0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9944 : Good s t9944 := shift hs t9944 36283883716705 0x5f50074e5000300133b0057d7000e0018c300583a001900196600585e0013005d5d0031a5001a006182003202001a00618100320400150065be003333001a0066100032ea00010065c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9945 : Good s t9945 := shift hs t9945 36283883716736 0x73b0074e500030016fd0057d7000e001da000583a00190018c300585e00130060d50031a5001a006534003202001a0061820032040015006b0e003333001a0065be0032ea00010066100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9946 : Good s t9946 := shift hs t9946 36283883716704 0x1c70074e500080005680057d700050005780057fa001c00073b00583a00090005f500585e001200119300323f0015001237003192000a00168b003290000f0012820031f400180016fd003202000d00133b003204001a00171a0032a9000700170e00321e00050013310032480002001da000333300160018c30032ea000d0019660033b6000d0060db0016ab00180060d50012d80017005d5d00130d000f0065340017b800090061820013d100130061810017f6001300655f0017f4001b0061660013bb001300619a0018260014006b0e00235e00050065be001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9947 : Good s t9947 := shift hs t9947 36283883716704 0x51800587b00100005680057d7000a0005780057fa001800073b00583a00170005f500585e000a00163400349f000700119300323f00120011a30031ac001d0011a10031a8000300123700319200120016100031cd00090012980031ba00120012400031a600180012190031a5000d0016790031db00190012f50031f9000200168b003290001e0012820031f4000f0016fd003202001600133b003204001000171a0032a9000300170e00321e000d0013310032480018001da000333300080018c30032ea000d0019660033b6001d0060db0016ab00060060bc00127c0003005d480012fc00060060d50012d80012005d5d00130d001700651a001a5b000900615e0015e2001b00618f001a8900020061820013d100020061810017f6000b00655f0017f400010061660013bb000300619a001826000b006b0e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9948 : Good s t9948 := shift hs t9948 36283883717635 0x5990074e5000300126d0057d7000e00135f00583a001900170000585e00130060f20031a5001a005d3c003202001a0061250032040015006162003333001a0061740032ea000100655e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9949 : Good s t9949 := shift hs t9949 36283883717666 0x4870074e50003000f650057d7000e00137400583a001900135f00585e0013005d300031a5001a005d18003202001a005d3c003204001500619a003333001a0061620032ea00010061740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9950 : Good s t9950 := shift hs t9950 36283883717697 0x4620074e50003000f940057d7000e00133100583a001900137400585e0013005d310031a5001a005d38003202001a005d180032040015006166003333001a00619a0032ea00010061620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9951 : Good s t9951 := shift hs t9951 36283883717728 0x5780074e500030012820057d7000e00170e00583a001900133100585e00130060eb0031a5001a0060fe003202001a005d38003204001500655f003333001a0061660032ea000100619a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9952 : Good s t9952 := shift hs t9952 36283883717696 0xf80074e500080004270057d700050005b20057fa001c00057800583a000900046200585e0012000e6500323f001500136c003192000a0012c1003290000f0013490031f40018001282003202000d000f94003204001a0019c10032a9000700171a00321e0005001388003248000200170e00333300160013310032ea000d0013740033b6000d005c460016ab00180060eb0012d80017005d3100130d000f0060fe0017b80009005d380013d10013005d180017f6001300650a0017f4001b0061200013bb001300614b001826001400655f00235e0005006166001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9953 : Good s t9953 := shift hs t9953 36283883717696 0x3d100587b00100004270057d7000a0005b20057fa001800057800583a001700046200585e000a00114e00349f0007000e6500323f0012000e970031ac001d000edb0031a8000300136c00319200120012370031cd0009000fa60031ba0012000e6e0031a600180012320031a5000d0012190031db0019000f1f0031f900020012c1003290001e0013490031f4000f0012820032020016000f9400320400100019c10032a9000300171a00321e000d001388003248001800170e00333300080013310032ea000d0013740033b6001d005c460016ab0006005ca000127c00030058620012fc00060060eb0012d80012005d3100130d00170060d5001a5b0009005d5d0015e2001b005d5b001a890002005d380013d10002005d180017f6000b00650a0017f400010061200013bb000300614b001826000b00655f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9954 : Good s t9954 := shift hs t9954 36283883718658 0x5850074e500030013be0057d7000e00132500583a00190016e300585e00130060ff0031a5001a005cf4003202001a0060da003204001500614b003333001a0061450032ea000100651e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9955 : Good s t9955 := shift hs t9955 36283883718689 0x4cd0074e5000300103e0057d7000e00138800583a001900132500585e0013005d290031a5001a005d25003202001a005cf40032040015006120003333001a00614b0032ea00010061450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9956 : Good s t9956 := shift hs t9956 36283883718720 0x5b20074e500030013490057d7000e00171a00583a001900138800585e00130060ce0031a5001a00612a003202001a005d25003204001500650a003333001a0061200032ea000100614b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells180 : List ℕ := [rawCell11520, rawCell11521, rawCell11522, rawCell11523, rawCell11524, rawCell11525, rawCell11526, rawCell11527, rawCell11528, rawCell11529, rawCell11530, rawCell11531, rawCell11532, rawCell11533, rawCell11534, rawCell11535, rawCell11536, rawCell11537, rawCell11538, rawCell11539, rawCell11540, rawCell11541, rawCell11542, rawCell11543, rawCell11544, rawCell11545, rawCell11546, rawCell11547, rawCell11548, rawCell11549, rawCell11550, rawCell11551, rawCell11552, rawCell11553, rawCell11554, rawCell11555, rawCell11556, rawCell11557, rawCell11558, rawCell11559, rawCell11560, rawCell11561, rawCell11562, rawCell11563, rawCell11564, rawCell11565, rawCell11566, rawCell11567, rawCell11568, rawCell11569, rawCell11570, rawCell11571, rawCell11572, rawCell11573, rawCell11574, rawCell11575, rawCell11576, rawCell11577, rawCell11578, rawCell11579, rawCell11580, rawCell11581, rawCell11582, rawCell11583]
noncomputable def group180 : Short.Bucket s stream stride := ⟨cells180,by decide +kernel,directPush (x:=rawCell11520) (by decide +kernel) q9893 (directPush (x:=rawCell11521) (by decide +kernel) q9894 (directPush (x:=rawCell11522) (by decide +kernel) q9895 (directPush (x:=rawCell11523) (by decide +kernel) q9896 (directPush (x:=rawCell11524) (by decide +kernel) q9897 (directPush (x:=rawCell11525) (by decide +kernel) q9898 (directPush (x:=rawCell11526) (by decide +kernel) q9899 (directPush (x:=rawCell11527) (by decide +kernel) q9900 (directPush (x:=rawCell11528) (by decide +kernel) q9901 (directPush (x:=rawCell11529) (by decide +kernel) q9902 (directPush (x:=rawCell11530) (by decide +kernel) q9903 (directPush (x:=rawCell11531) (by decide +kernel) q9904 (directPush (x:=rawCell11532) (by decide +kernel) q9905 (directPush (x:=rawCell11533) (by decide +kernel) q9906 (directPush (x:=rawCell11534) (by decide +kernel) q9907 (directPush (x:=rawCell11535) (by decide +kernel) q9908 (directPush (x:=rawCell11536) (by decide +kernel) q9909 (directPush (x:=rawCell11537) (by decide +kernel) q9910 (directPush (x:=rawCell11538) (by decide +kernel) q9911 (directPush (x:=rawCell11539) (by decide +kernel) q9912 (directPush (x:=rawCell11540) (by decide +kernel) q9913 (directPush (x:=rawCell11541) (by decide +kernel) q9914 (directPush (x:=rawCell11542) (by decide +kernel) q9915 (directPush (x:=rawCell11543) (by decide +kernel) q9916 (directPush (x:=rawCell11544) (by decide +kernel) q9917 (directPush (x:=rawCell11545) (by decide +kernel) q9918 (directPush (x:=rawCell11546) (by decide +kernel) q9919 (directPush (x:=rawCell11547) (by decide +kernel) q9920 (directPush (x:=rawCell11548) (by decide +kernel) q9921 (directPush (x:=rawCell11549) (by decide +kernel) q9922 (directPush (x:=rawCell11550) (by decide +kernel) q9923 (directPush (x:=rawCell11551) (by decide +kernel) q9924 (directPush (x:=rawCell11552) (by decide +kernel) q9925 (directPush (x:=rawCell11553) (by decide +kernel) q9926 (directPush (x:=rawCell11554) (by decide +kernel) q9927 (directPush (x:=rawCell11555) (by decide +kernel) q9928 (directPush (x:=rawCell11556) (by decide +kernel) q9929 (directPush (x:=rawCell11557) (by decide +kernel) q9930 (directPush (x:=rawCell11558) (by decide +kernel) q9931 (directPush (x:=rawCell11559) (by decide +kernel) q9932 (directPush (x:=rawCell11560) (by decide +kernel) q9933 (directPush (x:=rawCell11561) (by decide +kernel) q9934 (directPush (x:=rawCell11562) (by decide +kernel) q9935 (directPush (x:=rawCell11563) (by decide +kernel) q9936 (directPush (x:=rawCell11564) (by decide +kernel) q9937 (directPush (x:=rawCell11565) (by decide +kernel) q9938 (directPush (x:=rawCell11566) (by decide +kernel) q9939 (directPush (x:=rawCell11567) (by decide +kernel) q9940 (directPush (x:=rawCell11568) (by decide +kernel) q9941 (directPush (x:=rawCell11569) (by decide +kernel) q9942 (directPush (x:=rawCell11570) (by decide +kernel) q9943 (directPush (x:=rawCell11571) (by decide +kernel) q9944 (directPush (x:=rawCell11572) (by decide +kernel) q9945 (directPush (x:=rawCell11573) (by decide +kernel) q9946 (directPush (x:=rawCell11574) (by decide +kernel) q9947 (directPush (x:=rawCell11575) (by decide +kernel) q9948 (directPush (x:=rawCell11576) (by decide +kernel) q9949 (directPush (x:=rawCell11577) (by decide +kernel) q9950 (directPush (x:=rawCell11578) (by decide +kernel) q9951 (directPush (x:=rawCell11579) (by decide +kernel) q9952 (directPush (x:=rawCell11580) (by decide +kernel) q9953 (directPush (x:=rawCell11581) (by decide +kernel) q9954 (directPush (x:=rawCell11582) (by decide +kernel) q9955 (directPush (x:=rawCell11583) (by decide +kernel) q9956 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9957 : Good s t9957 := shift hs t9957 36283883718688 0xff0074e500080004990057d700050005fc0057fa001c0005b200583a00090004cd00585e00120010aa00323f001500184f003192000a001666003290000f00170b0031f40018001349003202000d00103e003204001a001b310032a900070019c100321e0005001600003248000200171a00333300160013880032ea000d0013250033b6000d005c860016ab00180060ce0012d80017005d2900130d000f00612a0017b80009005d250013d10013005cf40017f600130065260017f4001b0061690013bb001300619b001826001400650a00235e0005006120001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9958 : Good s t9958 := shift hs t9958 36283883718688 0x40500587b00100004990057d7000a0005fc0057fa00180005b200583a00170004cd00585e000a00139f00349f00070010aa00323f0012000eb40031ac001d0011650031a8000300184f003192001200136c0031cd00090010a40031ba0012000f680031a6001800137e0031a5000d0012320031db0019000fa20031f90002001666003290001e00170b0031f4000f001349003202001600103e0032040010001b310032a900030019c100321e000d001600003248001800171a00333300080013880032ea000d0013250033b6001d005c860016ab0006005c8800127c00030058440012fc00060060ce0012d80012005d2900130d00170060eb001a5b0009005d310015e2001b005d30001a890002005d250013d10002005cf40017f6000b0065260017f400010061690013bb000300619b001826000b00650a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9959 : Good s t9959 := shift hs t9959 36283883719681 0x60d0074e500030017640057d7000e00160000583a001900184600585e00130061520031a5001a005d7e003202001a0061160032040015006169003333001a00619b0032ea00010065600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9960 : Good s t9960 := shift hs t9960 36283883719712 0x5fc0074e5000300170b0057d7000e0019c100583a001900160000585e00130060d60031a5001a0060f7003202001a005d7e0032040015006526003333001a0061690032ea000100619b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9961 : Good s t9961 := shift hs t9961 36283883719680 0x1820074e500080005dd0057d700050007730057fa001c0005fc00583a000900060d00585e001200150700323f0015001d04003192000a001db5003290000f001da10031f4001800170b003202000d001764003204001a0021990032a90007001b3100321e0005001b4100324800020019c100333300160016000032ea000d0018460033b6000d0060820016ab00180060d60012d8001700615200130d000f0060f70017b80009005d7e0013d100130061160017f600130065380017f4001b00618a0013bb0013006565001826001400652600235e0005006169001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9962 : Good s t9962 := shift hs t9962 36283883719680 0x59b00587b00100005dd0057d7000a0007730057fa00180005fc00583a001700060d00585e000a0016c700349f000700150700323f00120014ca0031ac001d0018db0031a80003001d04003192001200184f0031cd00090018960031ba00120015f80031a60018001a640031a5000d00137e0031db00190014a60031f90002001db5003290001e001da10031f4000f00170b003202001600176400320400100021990032a90003001b3100321e000d001b4100324800180019c100333300080016000032ea000d0018460033b6001d0060820016ab0006005c9500127c0003005cf90012fc00060060d60012d8001200615200130d00170060ce001a5b0009005d290015e2001b0060ff001a890002005d7e0013d100020061160017f6000b0065380017f4000100618a0013bb0003006565001826000b00652600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9963 : Good s t9963 := shift hs t9963 36283883719680 0x1820074e500020005ad0057e4001c0005dd0057d700040007730057fa001b0005fc00583a001600060d00585e000d0016c700349f001500150700323f000a0014ca0031ac000a001d0400319200150015f80031a6001800137e0031db00050014a60031f90002001db50032900013001da10031f4000900170b003202001800176400320400110021990032a90014001b3100321e0002001b41003248000c0019c100333300060016000032ea000b0018460033b6000b0060820016ab000700666a0016fc00180060ce001a5b001b005d290015e200130060ff001a89001400629100139a001800629e00139700110060f70017b8000e005d7e0013d1000b0061160017f6000b0065380017f4001c00618a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9964 : Good s t9964 := Bundle.recover ready fiveMask_ok wiredM93R6S0 0 (by decide) t9964 q4939 (by decide +kernel) (by decide +kernel)
lemma q9965 : Good s t9965 := Bundle.recover ready fiveMask_ok wiredM93R6S0 5 (by decide) t9965 q6238 (by decide +kernel) (by decide +kernel)
lemma q9966 : Good s t9966 := Bundle.recover ready fiveMask_ok wiredM93R6S0 10 (by decide) t9966 q6239 (by decide +kernel) (by decide +kernel)
lemma q9967 : Good s t9967 := Bundle.recover ready fiveMask_ok wiredM93R28S0 45 (by decide) t9967 q3760 (by decide +kernel) (by decide +kernel)
lemma q9968 : Good s t9968 := shift hs t9968 36283883749379 0x5690074e500030016940057d7000e00135700583a001900170600585e0013005ccd0031a5001a006176003202001a0065280032040015006149003333001a0061990032ea00010065780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9969 : Good s t9969 := shift hs t9969 36283883749410 0x4770074e500030013190057d7000e00137a00583a001900135700585e001300586a0031a5001a006132003202001a0061760032040015006181003333001a0061490032ea00010061990033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9970 : Good s t9970 := shift hs t9970 36283883749441 0x4700074e500030012d30057d7000e00133b00583a001900137a00585e00130058620031a5001a00616a003202001a0061320032040015006182003333001a0061810032ea00010061490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9971 : Good s t9971 := shift hs t9971 36283883749440 0xf50074e5000800054e0057d700050004270057fa001c00056800583a000900047000585e0012000e2700323f0015000edb003192000a0016ff003290000f0012c10031f4001800168b003202000d0012d3003204001a0013490032a9000700128200321e0005000f9400324800020016fd003333001600133b0032ea000d00137a0033b6000d0060860016ab0018005ca00012d8001700586200130d000f0065170017b8000900616a0013d100130061320017f600130060fe0017f4001b005d380013bb0013005d18001826001400653400235e0005006182001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9972 : Good s t9972 := shift hs t9972 36283883749440 0x3ef00587b001000054e0057d7000a0004270057fa001800056800583a001700047000585e000a00109000349f0007000e2700323f0012000ee10031ac001d0011dc0031a80003000edb00319200120011a10031cd0009000f5b0031ba00120011da0031a60018000e6e0031a5000d0012400031db0019000f170031f900020016ff003290001e0012c10031f4000f00168b00320200160012d300320400100013490032a9000300128200321e000d000f9400324800180016fd003333000800133b0032ea000d00137a0033b6001d0060860016ab00060060d700127c0003005d0e0012fc0006005ca00012d8001200586200130d00170060bc001a5b0009005d480015e2001b005d37001a89000200616a0013d100020061320017f6000b0060fe0017f40001005d380013bb0003005d18001826000b00653400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9973 : Good s t9973 := shift hs t9973 36283883750402 0x4370074e500030013c20057d7000e000f6500583a001900126d00585e0013005cb00031a5001a005d05003202001a0060de0032040015005d18003333001a005d3c0032ea00010061250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9974 : Good s t9974 := shift hs t9974 36283883750433 0x3380074e500030010040057d7000e000f9400583a0019000f6500585e00130058440031a5001a005d32003202001a005d050032040015005d38003333001a005d180032ea0001005d3c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9975 : Good s t9975 := shift hs t9975 36283883750464 0x4270074e500030012c10057d7000e00128200583a0019000f9400585e0013005c880031a5001a0060f3003202001a005d3200320400150060fe003333001a005d380032ea0001005d180033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9976 : Good s t9976 := shift hs t9976 36283883750432 0x600074e5000800047f0057d700050004990057fa001c00042700583a000900033800585e0012000c5500323f0015001165003192000a00166d003290000f0016660031f400180012c1003202000d001004003204001a00170b0032a9000700134900321e000500103e00324800020012820033330016000f940032ea000d000f650033b6000d005c640016ab0018005c880012d8001700584400130d000f0060f30017b80009005d320013d10013005d050017f6001300612a0017f4001b005d250013bb0013005cf400182600140060fe00235e0005005d38001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9977 : Good s t9977 := shift hs t9977 36283883750432 0x2a700587b001000047f0057d7000a0004990057fa001800042700583a001700033800585e000a000eb800349f0007000c5500323f0012000c980031ac001d0010f00031a800030011650031920012000edb0031cd0009000d000031ba0012000f4a0031a60018000f680031a5000d000e6e0031db0019000c930031f9000200166d003290001e0016660031f4000f0012c10032020016001004003204001000170b0032a9000300134900321e000d00103e00324800180012820033330008000f940032ea000d000f650033b6001d005c640016ab0006005c8300127c000300587c0012fc0006005c880012d8001200584400130d0017005ca0001a5b00090058620015e2001b00586a001a890002005d320013d10002005d050017f6000b00612a0017f40001005d250013bb0003005cf4001826000b0060fe00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9978 : Good s t9978 := shift hs t9978 36283883751425 0x4ad0074e500030016ad0057d7000e00103e00583a00190013be00585e0013005cf90031a5001a005d3e003202001a0061080032040015005d25003333001a005cf40032ea00010060da0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9979 : Good s t9979 := shift hs t9979 36283883751456 0x4990074e500030016660057d7000e00134900583a001900103e00585e0013005c950031a5001a0060e2003202001a005d3e003204001500612a003333001a005d250032ea0001005cf40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9980 : Good s t9980 := shift hs t9980 36283883751424 0xe80074e500080005d20057d700050005dd0057fa001c00049900583a00090004ad00585e0012000e7600323f00150018db003192000a001d68003290000f001db50031f40018001666003202000d0016ad003204001a001da10032a9000700170b00321e00050017640032480002001349003333001600103e0032ea000d0013be0033b6000d00606c0016ab0018005c950012d80017005cf900130d000f0060e20017b80009005d3e0013d100130061080017f600130060f70017f4001b005d7e0013bb0013006116001826001400612a00235e0005005d25001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9981 : Good s t9981 := shift hs t9981 36283883751424 0x47400587b00100005d20057d7000a0005dd0057fa001800049900583a00170004ad00585e000a00110d00349f0007000e7600323f00120010930031ac001d0018cb0031a800030018db00319200120011650031cd00090011950031ba00120015eb0031a600180015f80031a5000d000f680031db001900101d0031f90002001d68003290001e001db50031f4000f00166600320200160016ad0032040010001da10032a9000300170b00321e000d0017640032480018001349003333000800103e0032ea000d0013be0033b6001d00606c0016ab0006005ca400127c0003005cce0012fc0006005c950012d80012005cf900130d0017005c88001a5b00090058440015e2001b005cb0001a890002005d3e0013d100020061080017f6000b0060f70017f40001005d7e0013bb0003006116001826000b00612a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9982 : Good s t9982 := shift hs t9982 36283883752448 0x5dd0074e50003001db50057d7000e00170b00583a001900176400585e00130062500031a5001a00627f003202001a00628000320400150060f7003333001a005d7e0032ea00010061160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9983 : Good s t9983 := shift hs t9983 36283883751424 0xe80074e500020004560057e4001c0005d20057d700040005dd0057fa001b00049900583a00160004ad00585e000d00110d00349f0015000e7600323f000a0010930031ac000a0018db00319200150015eb0031a60018000f680031db000500101d0031f90002001d680032900013001db50031f4000900166600320200180016ad0032040011001da10032a9001400170b00321e0002001764003248000c001349003333000600103e0032ea000b0013be0033b6000b00606c0016ab00070062500016fc0018005c88001a5b001b0058440015e20013005cb0001a89001400627f00139a001800628000139700110060e20017b8000e005d3e0013d1000b0061080017f6000b0060f70017f4001c005d7e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9984 : Good s t9984 := Bundle.recover ready fiveMask_ok wiredM93R6S0 15 (by decide) t9984 q4951 (by decide +kernel) (by decide +kernel)
lemma q9985 : Good s t9985 := Bundle.recover ready fiveMask_ok wiredM93R6S0 20 (by decide) t9985 q6240 (by decide +kernel) (by decide +kernel)
lemma q9986 : Good s t9986 := Bundle.recover ready fiveMask_ok wiredM93R28S0 50 (by decide) t9986 q3761 (by decide +kernel) (by decide +kernel)
lemma q9987 : Good s t9987 := shift hs t9987 36283883782146 0x5790074e5000300183d0057d7000e00131900583a001900169400585e0013005cc60031a5001a006146003202001a00654d0032040015006132003333001a0061760032ea00010065280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9988 : Good s t9988 := shift hs t9988 36283883782177 0x46e0074e500030013cc0057d7000e0012d300583a001900131900585e001300587c0031a5001a00611c003202001a006146003204001500616a003333001a0061320032ea00010061760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9989 : Good s t9989 := shift hs t9989 36283883782208 0x54e0074e500030016ff0057d7000e00168b00583a00190012d300585e0013005c830031a5001a006543003202001a00611c0032040015006517003333001a00616a0032ea00010061320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9990 : Good s t9990 := shift hs t9990 36283883782176 0xe60074e500080005c50057d7000500047f0057fa001c00054e00583a000900046e00585e0012000e1400323f00150010f0003192000a001aca003290000f00166d0031f400180016ff003202000d0013cc003204001a0016660032a900070012c100321e0005001004003248000200168b00333300160012d30032ea000d0013190033b6000d0060a60016ab0018005c830012d8001700587c00130d000f0065430017b8000900611c0013d100130061460017f600130060f30017f4001b005d320013bb0013005d05001826001400651700235e000500616a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9991 : Good s t9991 := shift hs t9991 36283883782176 0x3d800587b00100005c50057d7000a00047f0057fa001800054e00583a001700046e00585e000a00115600349f0007000e1400323f0012000e950031ac001d00149d0031a800030010f000319200120011dc0031cd0009000f620031ba00120013980031a60018000f4a0031a5000d0011da0031db0019000ef20031f90002001aca003290001e00166d0031f4000f0016ff00320200160013cc00320400100016660032a900030012c100321e000d001004003248001800168b00333300080012d30032ea000d0013190033b6001d0060a60016ab00060060ec00127c0003005d220012fc0006005c830012d8001200587c00130d00170060d7001a5b0009005d0e0015e2001b005d51001a89000200611c0013d100020061460017f6000b0060f30017f40001005d320013bb0003005d05001826000b00651700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9992 : Good s t9992 := shift hs t9992 36283883783169 0x4bb0074e500030016970057d7000e00100400583a00190013c200585e0013005cce0031a5001a005d4c003202001a0061360032040015005d32003333001a005d050032ea00010060de0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9993 : Good s t9993 := shift hs t9993 36283883783200 0x47f0074e5000300166d0057d7000e0012c100583a001900100400585e0013005ca40031a5001a006127003202001a005d4c00320400150060f3003333001a005d320032ea0001005d050033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9994 : Good s t9994 := shift hs t9994 36283883783168 0xeb0074e500080005cc0057d700050005d20057fa001c00047f00583a00090004bb00585e0012000e0300323f00150018cb003192000a001d46003290000f001d680031f4001800166d003202000d001697003204001a001db50032a9000700166600321e00050016ad00324800020012c100333300160010040032ea000d0013c20033b6000d00607d0016ab0018005ca40012d80017005cce00130d000f0061270017b80009005d4c0013d100130061360017f600130060e20017f4001b005d3e0013bb001300610800182600140060f300235e0005005d32001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9995 : Good s t9995 := shift hs t9995 36283883783168 0x47200587b00100005cc0057d7000a0005d20057fa001800047f00583a00170004bb00585e000a0010de00349f0007000e0300323f00120010c80031ac001d0018fa0031a800030018cb00319200120010f00031cd00090011170031ba00120015e70031a600180015eb0031a5000d000f4a0031db001900101a0031f90002001d46003290001e001d680031f4000f00166d00320200160016970032040010001db50032a9000300166600321e000d0016ad00324800180012c100333300080010040032ea000d0013c20033b6001d00607d0016ab0006005c9f00127c0003005d080012fc0006005ca40012d80012005cce00130d0017005c83001a5b000900587c0015e2001b005cc6001a890002005d4c0013d100020061360017f6000b0060e20017f40001005d3e0013bb0003006108001826000b0060f300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9996 : Good s t9996 := shift hs t9996 36283883784192 0x5d20074e50003001d680057d7000e00166600583a00190016ad00585e00130062140031a5001a006287003202001a00626300320400150060e2003333001a005d3e0032ea00010061080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9997 : Good s t9997 := shift hs t9997 36283883783168 0xeb0074e500020004460057e4001c0005cc0057d700040005d20057fa001b00047f00583a00160004bb00585e000d0010de00349f0015000e0300323f000a0010c80031ac000a0018cb00319200150015e70031a60018000f4a0031db000500101a0031f90002001d460032900013001d680031f4000900166d00320200180016970032040011001db50032a9001400166600321e00020016ad003248000c0012c100333300060010040032ea000b0013c20033b6000b00607d0016ab00070062140016fc0018005c83001a5b001b00587c0015e20013005cc6001a89001400628700139a001800626300139700110061270017b8000e005d4c0013d1000b0061360017f6000b0060e20017f4001c005d3e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9998 : Good s t9998 := Bundle.recover ready fiveMask_ok wiredM93R9S0 0 (by decide) t9998 q4951 (by decide +kernel) (by decide +kernel)
lemma q9999 : Good s t9999 := Bundle.recover ready fiveMask_ok wiredM93R6S0 25 (by decide) t9999 q4958 (by decide +kernel) (by decide +kernel)
lemma q10000 : Good s t10000 := Bundle.recover ready fiveMask_ok wiredM93R6S0 30 (by decide) t10000 q6242 (by decide +kernel) (by decide +kernel)
lemma q10001 : Good s t10001 := Bundle.recover ready fiveMask_ok wiredM93R28S0 55 (by decide) t10001 q3762 (by decide +kernel) (by decide +kernel)
lemma q10002 : Good s t10002 := shift hs t10002 36283883814913 0x5c90074e50003001a8f0057d7000e0013cc00583a001900183d00585e0013005d080031a5001a006137003202001a00654e003204001500611c003333001a0061460032ea000100654d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10003 : Good s t10003 := shift hs t10003 36283883814944 0x5c50074e50003001aca0057d7000e0016ff00583a00190013cc00585e0013005c9f0031a5001a006509003202001a0061370032040015006543003333001a00611c0032ea00010061460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10004 : Good s t10004 := shift hs t10004 36283883814912 0x1870074e500080007490057d700050005cc0057fa001c0005c500583a00090005c900585e00120010d800323f00150018fa003192000a0021b5003290000f001d460031f40018001aca003202000d001a8f003204001a001d680032a9000700166d00321e000500169700324800020016ff00333300160013cc0032ea000d00183d0033b6000d0064d90016ab0018005c9f0012d80017005d0800130d000f0065090017b800090061370013d1001300654e0017f600130061270017f4001b005d4c0013bb0013006136001826001400654300235e000500611c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10005 : Good s t10005 := shift hs t10005 36283883814912 0x56400587b00100007490057d7000a0005cc0057fa00180005c500583a00170005c900585e000a00147b00349f00070010d800323f00120017a10031ac001d001cf50031a800030018fa003192001200149d0031cd00090015040031ba0012001a690031a600180015e70031a5000d0013980031db00190013e20031f900020021b5003290001e001d460031f4000f001aca0032020016001a8f0032040010001d680032a9000300166d00321e000d00169700324800180016ff00333300080013cc0032ea000d00183d0033b6001d0064d90016ab000600613300127c00030060e90012fc0006005c9f0012d80012005d0800130d00170060ec001a5b0009005d220015e2001b0060e6001a8900020061370013d1000200654e0017f6000b0061270017f40001005d4c0013bb0003006136001826000b00654300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10006 : Good s t10006 := shift hs t10006 36283883815936 0x5cc0074e50003001d460057d7000e00166d00583a001900169700585e00130061e60031a5001a00625b003202001a0062580032040015006127003333001a005d4c0032ea00010061360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10007 : Good s t10007 := shift hs t10007 36283883814912 0x1870074e500020005a00057e4001c0007490057d700040005cc0057fa001b0005c500583a00160005c900585e000d00147b00349f00150010d800323f000a0017a10031ac000a0018fa0031920015001a690031a600180013980031db00050013e20031f900020021b50032900013001d460031f40009001aca0032020018001a8f0032040011001d680032a9001400166d00321e0002001697003248000c0016ff00333300060013cc0032ea000b00183d0033b6000b0064d90016ab00070061e60016fc00180060ec001a5b001b005d220015e200130060e6001a89001400625b00139a001800625800139700110065090017b8000e0061370013d1000b00654e0017f6000b0061270017f4001c005d4c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10008 : Good s t10008 := Bundle.recover ready fiveMask_ok wiredM93R9S0 5 (by decide) t10008 q4957 (by decide +kernel) (by decide +kernel)
lemma q10009 : Good s t10009 := Bundle.recover ready fiveMask_ok wiredM93R6S0 35 (by decide) t10009 q4962 (by decide +kernel) (by decide +kernel)
lemma q10010 : Good s t10010 := Bundle.recover ready fiveMask_ok wiredM93R9S0 10 (by decide) t10010 q6242 (by decide +kernel) (by decide +kernel)
lemma q10011 : Good s t10011 := Bundle.recover ready fiveMask_ok wiredM93R28S1 0 (by decide) t10011 q3763 (by decide +kernel) (by decide +kernel)
lemma q10012 : Good s t10012 := shift hs t10012 36283883847680 0x7490074e500030021b50057d7000e001aca00583a0019001a8f00585e001300625e0031a5001a0066ba003202001a0066980032040015006509003333001a0061370032ea000100654e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10013 : Good s t10013 := Bundle.recover ready fiveMask_ok wiredM93R9S0 15 (by decide) t10013 q4960 (by decide +kernel) (by decide +kernel)
lemma q10014 : Good s t10014 := Bundle.recover ready fiveMask_ok wiredM93R9S0 20 (by decide) t10014 q4961 (by decide +kernel) (by decide +kernel)
lemma q10015 : Good s t10015 := Bundle.recover ready fiveMask_ok wiredM93R9S0 25 (by decide) t10015 q4962 (by decide +kernel) (by decide +kernel)
lemma q10016 : Good s t10016 := Bundle.recover ready fiveMask_ok wiredM93R9S0 30 (by decide) t10016 q6243 (by decide +kernel) (by decide +kernel)
lemma q10017 : Good s t10017 := Bundle.recover ready fiveMask_ok wiredM93R28S1 5 (by decide) t10017 q3764 (by decide +kernel) (by decide +kernel)
lemma q10018 : Good s t10018 := Bundle.recover ready fiveMask_ok wiredM93R9S0 35 (by decide) t10018 q5022 (by decide +kernel) (by decide +kernel)
lemma q10019 : Good s t10019 := Bundle.recover ready fiveMask_ok wiredM93R9S0 40 (by decide) t10019 q6244 (by decide +kernel) (by decide +kernel)
lemma q10020 : Good s t10020 := Bundle.recover ready fiveMask_ok wiredM93R28S1 10 (by decide) t10020 q3765 (by decide +kernel) (by decide +kernel)
noncomputable def cells181 : List ℕ := [rawCell11584, rawCell11585, rawCell11586, rawCell11587, rawCell11588, rawCell11589, rawCell11590, rawCell11591, rawCell11592, rawCell11593, rawCell11594, rawCell11595, rawCell11596, rawCell11597, rawCell11598, rawCell11599, rawCell11600, rawCell11601, rawCell11602, rawCell11603, rawCell11604, rawCell11605, rawCell11606, rawCell11607, rawCell11608, rawCell11609, rawCell11610, rawCell11611, rawCell11612, rawCell11613, rawCell11614, rawCell11615, rawCell11616, rawCell11617, rawCell11618, rawCell11619, rawCell11620, rawCell11621, rawCell11622, rawCell11623, rawCell11624, rawCell11625, rawCell11626, rawCell11627, rawCell11628, rawCell11629, rawCell11630, rawCell11631, rawCell11632, rawCell11633, rawCell11634, rawCell11635, rawCell11636, rawCell11637, rawCell11638, rawCell11639, rawCell11640, rawCell11641, rawCell11642, rawCell11643, rawCell11644, rawCell11645, rawCell11646, rawCell11647]
noncomputable def group181 : Short.Bucket s stream stride := ⟨cells181,by decide +kernel,directPush (x:=rawCell11584) (by decide +kernel) q9957 (directPush (x:=rawCell11585) (by decide +kernel) q9958 (directPush (x:=rawCell11586) (by decide +kernel) q9959 (directPush (x:=rawCell11587) (by decide +kernel) q9960 (directPush (x:=rawCell11588) (by decide +kernel) q9961 (directPush (x:=rawCell11589) (by decide +kernel) q9962 (directPush (x:=rawCell11590) (by decide +kernel) q9963 (directPush (x:=rawCell11591) (by decide +kernel) q9964 (directPush (x:=rawCell11592) (by decide +kernel) q9965 (directPush (x:=rawCell11593) (by decide +kernel) q9966 (directPush (x:=rawCell11594) (by decide +kernel) q9967 (directPush (x:=rawCell11595) (by decide +kernel) q9968 (directPush (x:=rawCell11596) (by decide +kernel) q9969 (directPush (x:=rawCell11597) (by decide +kernel) q9970 (directPush (x:=rawCell11598) (by decide +kernel) q9971 (directPush (x:=rawCell11599) (by decide +kernel) q9972 (directPush (x:=rawCell11600) (by decide +kernel) q9973 (directPush (x:=rawCell11601) (by decide +kernel) q9974 (directPush (x:=rawCell11602) (by decide +kernel) q9975 (directPush (x:=rawCell11603) (by decide +kernel) q9976 (directPush (x:=rawCell11604) (by decide +kernel) q9977 (directPush (x:=rawCell11605) (by decide +kernel) q9978 (directPush (x:=rawCell11606) (by decide +kernel) q9979 (directPush (x:=rawCell11607) (by decide +kernel) q9980 (directPush (x:=rawCell11608) (by decide +kernel) q9981 (directPush (x:=rawCell11609) (by decide +kernel) q9982 (directPush (x:=rawCell11610) (by decide +kernel) q9983 (directPush (x:=rawCell11611) (by decide +kernel) q9984 (directPush (x:=rawCell11612) (by decide +kernel) q9985 (directPush (x:=rawCell11613) (by decide +kernel) q9986 (directPush (x:=rawCell11614) (by decide +kernel) q9987 (directPush (x:=rawCell11615) (by decide +kernel) q9988 (directPush (x:=rawCell11616) (by decide +kernel) q9989 (directPush (x:=rawCell11617) (by decide +kernel) q9990 (directPush (x:=rawCell11618) (by decide +kernel) q9991 (directPush (x:=rawCell11619) (by decide +kernel) q9992 (directPush (x:=rawCell11620) (by decide +kernel) q9993 (directPush (x:=rawCell11621) (by decide +kernel) q9994 (directPush (x:=rawCell11622) (by decide +kernel) q9995 (directPush (x:=rawCell11623) (by decide +kernel) q9996 (directPush (x:=rawCell11624) (by decide +kernel) q9997 (directPush (x:=rawCell11625) (by decide +kernel) q9998 (directPush (x:=rawCell11626) (by decide +kernel) q9999 (directPush (x:=rawCell11627) (by decide +kernel) q10000 (directPush (x:=rawCell11628) (by decide +kernel) q10001 (directPush (x:=rawCell11629) (by decide +kernel) q10002 (directPush (x:=rawCell11630) (by decide +kernel) q10003 (directPush (x:=rawCell11631) (by decide +kernel) q10004 (directPush (x:=rawCell11632) (by decide +kernel) q10005 (directPush (x:=rawCell11633) (by decide +kernel) q10006 (directPush (x:=rawCell11634) (by decide +kernel) q10007 (directPush (x:=rawCell11635) (by decide +kernel) q10008 (directPush (x:=rawCell11636) (by decide +kernel) q10009 (directPush (x:=rawCell11637) (by decide +kernel) q10010 (directPush (x:=rawCell11638) (by decide +kernel) q10011 (directPush (x:=rawCell11639) (by decide +kernel) q10012 (directPush (x:=rawCell11640) (by decide +kernel) q10013 (directPush (x:=rawCell11641) (by decide +kernel) q10014 (directPush (x:=rawCell11642) (by decide +kernel) q10015 (directPush (x:=rawCell11643) (by decide +kernel) q10016 (directPush (x:=rawCell11644) (by decide +kernel) q10017 (directPush (x:=rawCell11645) (by decide +kernel) q10018 (directPush (x:=rawCell11646) (by decide +kernel) q10019 (directPush (x:=rawCell11647) (by decide +kernel) q10020 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q10021 : Good s t10021 := Bundle.recover ready fiveMask_ok wiredM93R28S1 15 (by decide) t10021 q3766 (by decide +kernel) (by decide +kernel)
lemma q10022 : Good s t10022 := shift hs t10022 36283884765187 0x57b0074e500030012330057d7000e0012de00583a00190016f100585e00130060f80031a5001a005d65003202001a00614c003204001500617b003333001a0061800032ea000100653c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10023 : Good s t10023 := shift hs t10023 36283884765218 0x4890074e50003000f1d0057d7000e0012ae00583a00190012de00585e0013005d040031a5001a005d37003202001a005d65003204001500618f003333001a00617b0032ea00010061800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10024 : Good s t10024 := shift hs t10024 36283884765249 0x4660074e50003000f170057d7000e0012f500583a00190012ae00585e0013005d0d0031a5001a005d48003202001a005d37003204001500615e003333001a00618f0032ea000100617b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10025 : Good s t10025 := shift hs t10025 36283884765280 0x55f0074e500030012400057d7000e00167900583a00190012f500585e00130061020031a5001a0060bc003202001a005d48003204001500651a003333001a00615e0032ea000100618f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10026 : Good s t10026 := shift hs t10026 36283884765248 0xf20074e5000800041e0057d700050004110057fa001c00055f00583a000900046600585e0012000e3a00323f0015000e97003192000a0011da003290000f000e6e0031f40018001240003202000d000f17003204001a0012320032a9000700121900321e0005000f1f003248000200167900333300160012f50032ea000d0012ae0033b6000d00609c0016ab00180061020012d80017005d0d00130d000f0060bc0017b80009005d480013d10013005d370017f600130060d50017f4001b005d5d0013bb0013005d5b001826001400651a00235e000500615e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10027 : Good s t10027 := shift hs t10027 36283884765248 0x3d400587b001000041e0057d7000a0004110057fa001800055f00583a001700046600585e000a0010ea00349f0007000e3a00323f001200119e0031ac001d000ee10031a80003000e9700319200120011a30031cd0009000f210031ba00120012160031a6001800121e0031a5000d0016980031db001900128b0031f900020011da003290001e000e6e0031f4000f0012400032020016000f1700320400100012320032a9000300121900321e000d000f1f003248001800167900333300080012f50032ea000d0012ae0033b6001d00609c0016ab00060060db00127c0003005d230012fc00060061020012d80012005d0d00130d0017006535001a5b000900619f0015e2001b00612e001a890002005d480013d10002005d370017f6000b0060d50017f40001005d5d0013bb0003005d5b001826000b00651a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10028 : Good s t10028 := shift hs t10028 36283884766210 0x41d0074e50003000ea20057d7000e000f3d00583a001900125500585e00130060f90031a5001a00586a003202001a005ccd0032040015005d5b003333001a005d640032ea00010061150033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10029 : Good s t10029 := shift hs t10029 36283884766241 0x31a0074e50003000c930057d7000e000f1f00583a0019000f3d00585e0013005d1b0031a5001a005862003202001a00586a0032040015005d5d003333001a005d5b0032ea0001005d640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10030 : Good s t10030 := shift hs t10030 36283884766272 0x4110074e50003000e6e0057d7000e00121900583a0019000f1f00585e00130060890031a5001a005ca0003202001a00586200320400150060d5003333001a005d5d0032ea0001005d5b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10031 : Good s t10031 := shift hs t10031 36283884766240 0x5e0074e500080002e10057d7000500041f0057fa001c00041100583a000900031a00585e0012000c3d00323f0015000eb4003192000a000f4a003290000f000f680031f40018000e6e003202000d000c93003204001a00137e0032a9000700123200321e0005000fa200324800020012190033330016000f1f0032ea000d000f3d0033b6000d005c890016ab00180060890012d80017005d1b00130d000f005ca00017b800090058620013d1001300586a0017f600130060eb0017f4001b005d310013bb0013005d3000182600140060d500235e0005005d5d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10032 : Good s t10032 := shift hs t10032 36283884766240 0x29700587b00100002e10057d7000a00041f0057fa001800041100583a001700031a00585e000a000e7000349f0007000c3d00323f0012000ead0031ac001d000c980031a80003000eb40031920012000e970031cd0009000cef0031ba0012000e6c0031a600180011f70031a5000d00121e0031db0019000ef00031f90002000f4a003290001e000f680031f4000f000e6e0032020016000c93003204001000137e0032a9000300123200321e000d000fa200324800180012190033330008000f1f0032ea000d000f3d0033b6001d005c890016ab0006005c4600127c000300582d0012fc00060060890012d80012005d1b00130d0017006102001a5b0009005d0d0015e2001b005d04001a8900020058620013d1000200586a0017f6000b0060eb0017f40001005d310013bb0003005d30001826000b0060d500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10033 : Good s t10033 := shift hs t10033 36283884767233 0x4210074e5000300101d0057d7000e000fa200583a001900124c00585e00130061280031a5001a005844003202001a005cb00032040015005d31003333001a005d300032ea00010060f20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10034 : Good s t10034 := shift hs t10034 36283884767264 0x41f0074e50003000f680057d7000e00123200583a0019000fa200585e00130060df0031a5001a005c88003202001a00584400320400150060eb003333001a005d310032ea0001005d300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10035 : Good s t10035 := shift hs t10035 36283884767232 0xd20074e500080004560057d700050005ad0057fa001c00041f00583a000900042100585e0012000c7900323f00150014ca003192000a0015eb003290000f0015f80031f40018000f68003202000d00101d003204001a001a640032a9000700137e00321e00050014a600324800020012320033330016000fa20032ea000d00124c0033b6000d00607a0016ab00180060df0012d8001700612800130d000f005c880017b800090058440013d10013005cb00017f600130060ce0017f4001b005d290013bb00130060ff00182600140060eb00235e0005005d31001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10036 : Good s t10036 := shift hs t10036 36283884767232 0x3cc00587b00100004560057d7000a0005ad0057fa001800041f00583a001700042100585e000a000e6200349f0007000c7900323f00120012b20031ac001d0010930031a800030014ca0031920012000eb40031cd0009000f6f0031ba001200131c0031a600180018c80031a5000d0011f70031db00190012750031f900020015eb003290001e0015f80031f4000f000f68003202001600101d0032040010001a640032a9000300137e00321e000d0014a600324800180012320033330008000fa20032ea000d00124c0033b6001d00607a0016ab0006005c8600127c0003005cb40012fc00060060df0012d8001200612800130d0017006089001a5b0009005d1b0015e2001b0060f9001a8900020058440013d10002005cb00017f6000b0060ce0017f40001005d290013bb00030060ff001826000b0060eb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10037 : Good s t10037 := shift hs t10037 36283884768256 0x5ad0074e500030015f80057d7000e00137e00583a00190014a600585e00130064e10031a5001a005c95003202001a005cf900320400150060ce003333001a005d290032ea00010060ff0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10038 : Good s t10038 := shift hs t10038 36283884767232 0xd20074e5000200057a0057e4001c0004560057d700040005ad0057fa001b00041f00583a001600042100585e000d000e6200349f0015000c7900323f000a0012b20031ac000a0014ca003192001500131c0031a600180011f70031db00050012750031f900020015eb00329000130015f80031f40009000f68003202001800101d0032040011001a640032a9001400137e00321e00020014a6003248000c0012320033330006000fa20032ea000b00124c0033b6000b00607a0016ab00070064e10016fc0018006089001a5b001b005d1b0015e200130060f9001a890014005c9500139a0018005cf90013970011005c880017b8000e0058440013d1000b005cb00017f6000b0060ce0017f4001c005d290013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10039 : Good s t10039 := Bundle.recover ready fiveMask_ok wiredM93R6S0 40 (by decide) t10039 q4973 (by decide +kernel) (by decide +kernel)
lemma q10040 : Good s t10040 := Bundle.recover ready fiveMask_ok wiredM93R6S0 45 (by decide) t10040 q4974 (by decide +kernel) (by decide +kernel)
lemma q10041 : Good s t10041 := Bundle.recover ready fiveMask_ok wiredM93R6S0 50 (by decide) t10041 q6245 (by decide +kernel) (by decide +kernel)
lemma q10042 : Good s t10042 := Bundle.recover ready fiveMask_ok wiredM93R6S0 55 (by decide) t10042 q6246 (by decide +kernel) (by decide +kernel)
lemma q10043 : Good s t10043 := shift hs t10043 36283884797954 0x41b0074e500030012110057d7000e000f1d00583a001900123300585e0013005c7a0031a5001a005d51003202001a00610b0032040015005d37003333001a005d650032ea000100614c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10044 : Good s t10044 := shift hs t10044 36283884797985 0x3170074e50003000ef20057d7000e000f1700583a0019000f1d00585e001300582d0031a5001a005d0e003202001a005d510032040015005d48003333001a005d370032ea0001005d650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10045 : Good s t10045 := shift hs t10045 36283884798016 0x41e0074e500030011da0057d7000e00124000583a0019000f1700585e0013005c460031a5001a0060d7003202001a005d0e00320400150060bc003333001a005d480032ea0001005d370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10046 : Good s t10046 := shift hs t10046 36283884797984 0x5d0074e5000800040d0057d700050002e10057fa001c00041e00583a000900031700585e0012000c3e00323f0015000c98003192000a001398003290000f000f4a0031f400180011da003202000d000ef2003204001a000f680032a90007000e6e00321e0005000c9300324800020012400033330016000f170032ea000d000f1d0033b6000d0060ad0016ab0018005c460012d8001700582d00130d000f0060d70017b80009005d0e0013d10013005d510017f60013005ca00017f4001b0058620013bb001300586a00182600140060bc00235e0005005d48001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10047 : Good s t10047 := shift hs t10047 36283884797984 0x29300587b001000040d0057d7000a0002e10057fa001800041e00583a001700031700585e000a000df100349f0007000c3e00323f0012000eaf0031ac001d000e950031a80003000c980031920012000ee10031cd0009000cf90031ba00120011fe0031a60018000e6c0031a5000d0012160031db0019000f030031f90002001398003290001e000f4a0031f4000f0011da0032020016000ef20032040010000f680032a90003000e6e00321e000d000c9300324800180012400033330008000f170032ea000d000f1d0033b6001d0060ad0016ab000600608600127c0003005d0f0012fc0006005c460012d8001200582d00130d00170060db001a5b0009005d230015e2001b005d01001a890002005d0e0013d10002005d510017f6000b005ca00017f400010058620013bb000300586a001826000b0060bc00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10048 : Good s t10048 := shift hs t10048 36283884798977 0x3160074e5000300101a0057d7000e000c9300583a0019000ea200585e0013005cb40031a5001a00587c003202001a005cc60032040015005862003333001a00586a0032ea0001005ccd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10049 : Good s t10049 := shift hs t10049 36283884799008 0x2e10074e50003000f4a0057d7000e000e6e00583a0019000c9300585e0013005c860031a5001a005c83003202001a00587c0032040015005ca0003333001a0058620032ea000100586a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10050 : Good s t10050 := shift hs t10050 36283884798976 0x570074e500080004460057d700050004560057fa001c0002e100583a000900031600585e0012000b8900323f0015001093003192000a0015e7003290000f0015eb0031f40018000f4a003202000d00101a003204001a0015f80032a90007000f6800321e000500101d0032480002000e6e0033330016000c930032ea000d000ea20033b6000d0060700016ab0018005c860012d80017005cb400130d000f005c830017b8000900587c0013d10013005cc60017f60013005c880017f4001b0058440013bb0013005cb00018260014005ca000235e0005005862001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
