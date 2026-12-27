module
public import FirstSliceBulk019M00011
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell1727 : ℕ := by
  run_tac
    let w := short (thin 40 0x543960b9f2aa7725c4b34b76409547ca51dea5094b795da77286882848f7d04d56152a172b084e83504d0cd5414254043c99883d1a90b0552108984070968354790c4242084c441a94687505da32243430fb68d154d4934dabc6d3494dd6b6954d09591a129734b3aa80337cd0e655a59e7401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1523 : ℕ := Short.expand stream stride rawCell1727
def rawCell1728 : ℕ := by
  run_tac
    let w := short (thin 10 0x28aa51a7220e51e43311284e475ad29bb5a9c36ab37cd6a655a09f0c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1524 : ℕ := Short.expand stream stride rawCell1728
def rawCell1729 : ℕ := by
  run_tac
    let w := short (thin 10 0x277251a6620e84b432a3c84e2edad4a7b5a5376aa75506a6f9a0ccab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1525 : ℕ := Short.expand stream stride rawCell1729
def rawCell1730 : ℕ := by
  run_tac
    let w := short (thin 28 0x595951285294d9cae4ee4a9a2a9652b88564750546d20f8864309988353910d09e6a789840b18e80a12d0b28f20d88941b0cad622edabc8eb4f94f692a6ed4e70da9a0d41b9ff6a67b5050eaa02cdf341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1526 : ℕ := Short.expand stream stride rawCell1730
def rawCell1731 : ℕ := by
  run_tac
    let w := short (thin 40 0x8b69612852a8d9cac4ee4b7a2a95489a51e5710919221d57f40723a84910504a1421242343100283509d0ca41a028da43d10c83d3310b27221013cd4713083631d0c425a0851e41b112876195a32293434d868d176d4a475abc553494d36b71d8d094dda14e1b4b41a8033fed0cf6a059d5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1527 : ℕ := Short.expand stream stride rawCell1731
def rawCell1732 : ℕ := by
  run_tac
    let w := short (thin 10 0xd9ca1c4320e89843318e84cd660d50135a9ba6aa83506a7fda09ed401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1528 : ℕ := Short.expand stream stride rawCell1732
def rawCell1733 : ℕ := by
  run_tac
    let w := short (thin 35 0xb2b28a5825e4a14a43672b73b92da8aa56a2695595c41464882a4750aa11a1842740a90680a36909c432094cc4309c88444f35a44c2028c741909681947905c44a0b86568e6b30622a9ada69b538ec6a9404d626e9a8ca7b4e537697386d2d06a0e4ffb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1529 : ℕ := Short.expand stream stride rawCell1733
def rawCell1734 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 1579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1530 : ℕ := Short.expand stream stride rawCell1734
def rawCell1735 : ℕ := by
  run_tac
    let w := short (thin 10 0x275a51bfe20e4a543304c84d199ad4d335a3c582b338d6a709a09d4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1531 : ℕ := Short.expand stream stride rawCell1735
def rawCell1736 : ℕ := by
  run_tac
    let w := short (thin 10 0x18a251a5e20e4ee43294a84c3edad4b835a9a66ab318d6a671a0ce1341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1532 : ℕ := Short.expand stream stride rawCell1736
def rawCell1737 : ℕ := by
  run_tac
    let w := short (thin 10 0x265e51c16a0e8734329dc84d121ad1cc41a9706aa7b306a631a0cce341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1533 : ℕ := Short.expand stream stride rawCell1737
def rawCell1738 : ℕ := by
  run_tac
    let w := short (thin 28 0x2a495133129573e5e4cbca9628964f828569dca543a20f54043105a8352f10d26620746a40a15480a1cd0b27720d4a541b16cd61121ab87db4f3988132e0d4e699a9cb035b5646a6a5cd50f6602cc6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1534 : ℕ := Short.expand stream stride rawCell1738
def rawCell1739 : ℕ := by
  run_tac
    let w := short (thin 40 0x55c9613312a973e5c4cbcb76289547aa51df05094b615d3e04074ee548e9504d0215246e43142e5350e10cd3494287443ca8083e0b50b25e2104cc4068d48342a90c439a084ee41a94a8762d9a3476b4345868c890d483edabc78b494b86b6950d0a5c1a14d334b960682ac8d0d4b9a59ecc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1535 : ℕ := Short.expand stream stride rawCell1739
def rawCell1740 : ℕ := by
  run_tac
    let w := short (thin 10 0x16c651a62a0e0aa4328f684d361ad29eb5a9486aaac8d694b9a0cafb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1536 : ℕ := Short.expand stream stride rawCell1740
def rawCell1741 : ℕ := by
  run_tac
    let w := short (thin 10 0x173e51aa020e46a43215484d149ad4ae35a53d6ab2c0d69591a0a97341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1537 : ℕ := Short.expand stream stride rawCell1741
def rawCell1742 : ℕ := by
  run_tac
    let w := short (thin 28 0x28595136329650a5e2e7ca95b1964b188555fd0543820f8da430a808353150d4432074cc40a9c88091a90b05520d47b41b14cd61149aba6c34f95c692a7ad4e521a9ca7b5b5376a7386d52581a2ab2341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1538 : ℕ := Short.expand stream stride rawCell1742
def rawCell1743 : ℕ := by
  run_tac
    let w := short (thin 40 0x5419613632aa50a5c2e7cb75b19554bf29d6310951915d5c3406afe84a9dca4d2995243a43084683685cacd3a94287043d1b483d5010b262a108864069988353910c2352080aa41a8f6876299a325bb4347368c8a4d49361aba243490fb6b68ccd094f5a14a434b94f682a6ed0e70da5cb0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1539 : ℕ := Short.expand stream stride rawCell1743
def rawCell1744 : ℕ := by
  run_tac
    let w := short (thin 10 0x250a51c6d20e4cc4329c884e3a9ad4d9b5a9f26ab29ed694dda0ce1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1540 : ℕ := Short.expand stream stride rawCell1744
def rawCell1745 : ℕ := by
  run_tac
    let w := short (thin 35 0x50b2894065e4d8ca4942976b9f2d96c656d2fcb558c4154645295fd0aa1d218a1728b4ea50a1c109c6d20954043098a8462190a2662024e44188d48182a905a3da0b8a668f1d4d61121ad87db534666a9366d627c9a8cae34e53d697290d2e53dae29bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1541 : ℕ := Short.expand stream stride rawCell1745
def rawCell1746 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 1579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1542 : ℕ := Short.expand stream stride rawCell1746
def rawCell1747 : ℕ := by
  run_tac
    let w := short (thin 10 0x266e51c4d20e4bc432ff884d1cdad4b0b5a3db82b2e0d6a699a09e2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1543 : ℕ := Short.expand stream stride rawCell1747
def rawCell1748 : ℕ := by
  run_tac
    let w := short (thin 10 0x266251c3a20e82d43297884d2ddad1ee41a9616aa73106a5c1a0cd3341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1544 : ℕ := Short.expand stream stride rawCell1748
def rawCell1749 : ℕ := by
  run_tac
    let w := short (thin 28 0x5559506a25166c65e4cc4a999b9651d685570d0508f6af8704310e88362690d46d20754040a98a80a0b50b25e20d7fc41a6030612ddaba39b4f3dc8132c2d4cf6e09cae35b53d6a7290d50e6202cb8341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1545 : ℕ := Short.expand stream stride rawCell1749
def rawCell1750 : ℕ := by
  run_tac
    let w := short (thin 40 0x8b49606a252a6c65c4cc4b799b95487e51e3ad091c2a1d925406b86848f81049f3a127f14308748351b90ca2b20211ed7d0e083e1d10b44d2108da406a808353150c416a084bc41aff8874c060349334390a68c96ed491cdabc76b494586b71c8d0a585a11edc0b95c682a7ad0e521a59cc401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1546 : ℕ := Short.expand stream stride rawCell1750
def rawCell1751 : ℕ := by
  run_tac
    let w := short (thin 10 0x26c651c3820e54043298a84e465ad4fab5aa186ab2b8d694f5a0ca4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1547 : ℕ := Short.expand stream stride rawCell1751
def rawCell1752 : ℕ := by
  run_tac
    let w := short (thin 35 0xaab28a3125e1a89449b19773312da66e56a1f9558eb41470a82970d0abf8a1846e40a8ac80847b59c382098744311348463690a2a02024c541905a8192f105bfe20b30180f232d623b5ada2c3538e46a93ead62861a89ee40e9616967b702e571ae29eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1548 : ℕ := Short.expand stream stride rawCell1752
def rawCell1753 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 1623)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1549 : ℕ := Short.expand stream stride rawCell1753
def rawCell1754 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1550 : ℕ := Short.expand stream stride rawCell1754
def rawCell1755 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1551 : ℕ := Short.expand stream stride rawCell1755
def rawCell1756 : ℕ := by
  run_tac
    let w := short (thin 10 0xbb0a1bb4a0e81e43304084d1e60d441b5a9016aa62906a4dda096ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1552 : ℕ := Short.expand stream stride rawCell1756
def rawCell1757 : ℕ := by
  run_tac
    let w := short (thin 10 0x25ee5195b20e3a8432e1284c7f5ad14435a5e16aac74d699b9a0d57341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1553 : ℕ := Short.expand stream stride rawCell1757
def rawCell1758 : ℕ := by
  run_tac
    let w := short (thin 10 0x183a51ca814e32943263284e81f5d148b5a2a16aac70d699d9a0b1d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1554 : ℕ := Short.expand stream stride rawCell1758
def rawCell1759 : ℕ := by
  run_tac
    let w := short (thin 10 0x26ae51945a0e6f343265284c7d5ad2ed35a2916ab518d698e1a0b3b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1555 : ℕ := Short.expand stream stride rawCell1759
def rawCell1760 : ℕ := by
  run_tac
    let w := short (thin 28 0x3b0950b5729560a5e4d5ca960e96522e554d690515020f8812b0516836540ad162a072bb40b2d6509bcd0b194a0d31941a3aed607d5abd03eaf5da692522d4ca85a9ad935b2ac6a652cd52a31a2b1c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1556 : ℕ := Short.expand stream stride rawCell1760
def rawCell1761 : ℕ := by
  run_tac
    let w := short (thin 40 0x362a0b572a960a5c4d5cb760e95471481e45ca915121d31a4066b4849d95049d32128782b10665349e10cc6d1422a043d10253ca2d0b4a81502c54065768365acac379a0832941a63287475da3108b43a1ed4c3ead4a81f5bad1b4924a6b64a4d08a45a1150b4b5b2682558d0ca59a5d46341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1557 : ℕ := Short.expand stream stride rawCell1761
def rawCell1762 : ℕ := by
  run_tac
    let w := short (thin 10 0x16b251ce494e96d2b254c84c7d1ad5316ba2666aa52cd68a49a0aefb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1558 : ℕ := Short.expand stream stride rawCell1762
def rawCell1763 : ℕ := by
  run_tac
    let w := short (thin 10 0xb5651a2194e96b2b32da54e86f5d52bebaa62d6a558d68a59a0949341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1559 : ℕ := Short.expand stream stride rawCell1763
def rawCell1764 : ℕ := by
  run_tac
    let w := short (thin 10 0x160a51c4094e2bb4332d654c809ad11f35aa57d6ab64d68ab1a094b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1560 : ℕ := Short.expand stream stride rawCell1764
def rawCell1765 : ℕ := by
  run_tac
    let w := short (thin 28 0x17095050129566e5e2c14a92d5964904554bed0548194f8e52b110253510cad1942072c540b300508aed0b4b594d96d29b33dae0809abd0deaf23e6934aface98b59b0235b2856a655ad516c9a2956341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1561 : ℕ := Short.expand stream stride rawCell1765
def rawCell1766 : ℕ := by
  run_tac
    let w := short (thin 40 0x7289605012a966e5c2c14b72d59553fc51d208a948b15d9812865f6848d6904cf015239c2b109e5360ccaca129429032bd1ca53e204ab22195032840658a836600ac15da0896b29b2da57667b534e3ea3799d4c404d4a86f5b8fab49a07d77419a8a95f515316ab60468250ad0cab5a5ad9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1562 : ℕ := Short.expand stream stride rawCell1766
def rawCell1767 : ℕ := by
  run_tac
    let w := short (thin 10 0x174e51cb994e9802b25b284c90dad52feba28f6aa50ad68ab5a0aeb341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1563 : ℕ := Short.expand stream stride rawCell1767
def rawCell1768 : ℕ := by
  run_tac
    let w := short (thin 10 0x166e51c7294e2c543330054c7f9ad13935aa5fd6ac08d68a15a0956b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1564 : ℕ := Short.expand stream stride rawCell1768
def rawCell1769 : ℕ := by
  run_tac
    let w := short (thin 28 0x2f0950ac92964de5e2cdca95d39649de5561ad0516920f2a14311ca5365ccad38420732840a668808b150b4c014d2d941a3acd607f9ab921b4f2726934bfacca3da9b03b5b2c16a6c42d51811a2942b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1565 : ℕ := Short.expand stream stride rawCell1769
def rawCell1770 : ℕ := by
  run_tac
    let w := short (thin 40 0x9e3960ac92aa4de5c2cdcb75d39553ea51d3bca915e21d5584070d6848bed049c4a1285c2b04b283613cacc551422d243c54283e394ab4b9950708406650834cd10c162a0898029a5b2874759a34daea3a10d4c3fcd4890dab901349a1bd763e8d0a97f51147b4b607682582d0d885a5b02341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1566 : ℕ := Short.expand stream stride rawCell1770
def rawCell1771 : ℕ := by
  run_tac
    let w := short (thin 10 0x24de51950a0e32843266884d6e1ad15435a2996aac0ed68b05a0b10b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1567 : ℕ := Short.expand stream stride rawCell1771
def rawCell1772 : ℕ := by
  run_tac
    let w := short (thin 35 0x5e12894aa5e2b24a4937976b372d974e56cfa9554ef29457882a1ad0ac2e15884f28b154508b4909950a098e52b12e6545c210a19420233441858a81a600a596ca0b1d668eb70d60809add0deb31f46a8550d60a65a893934ea5fd5651ed2d81dae160b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1568 : ℕ := Short.expand stream stride rawCell1772
def rawCell1773 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 760)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1569 : ℕ := Short.expand stream stride rawCell1773
def rawCell1774 : ℕ := by
  run_tac
    let w := short (thin 10 0x15da51956a0e95a2b256c84e7935d144b5a5db6aa542d68a21a0af0b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1570 : ℕ := Short.expand stream stride rawCell1774
def rawCell1775 : ℕ := by
  run_tac
    let w := short (thin 10 0xb6251c9214e9502b32b454de675d14a35a2896aa522d68a85a0944341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1571 : ℕ := Short.expand stream stride rawCell1775
def rawCell1776 : ℕ := by
  run_tac
    let w := short (thin 10 0x16ae5195020e28b4332a054e71f5d2f235a2946aabb4d68a45a0950b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1572 : ℕ := Short.expand stream stride rawCell1776
def rawCell1777 : ℕ := by
  run_tac
    let w := short (thin 28 0x156950c27294a025e2d5ca92d8964874556604a5169a0f9032b0540836490ad47294788128a886508a2d0b4a814d95a29a3c4d6271f5bbcceaf5e4692528d4ca25a991f35ba57d674c5ad1769a2948b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1573 : ℕ := Short.expand stream stride rawCell1777
def rawCell1778 : ℕ := by
  run_tac
    let w := short (thin 40 0x6aa960c272a8a025c2d5cb72d895537051d0e8a949015d34e407302548c6904d1f1528542b07385361e0aca111422d343d20653ca810b4921508e528710253510cac145a0895029b2b4574789a3105b43a1fd4d38fac9e675b908b49a1ed77425a88a51a1144b4b23e6834afa8e98b55aed341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1574 : ℕ := Short.expand stream stride rawCell1778
def rawCell1779 : ℕ := by
  run_tac
    let w := short (thin 10 0xb0251c8594e4432b339254e8435d544eba2686ab4afaea98b50933341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1575 : ℕ := Short.expand stream stride rawCell1779
def rawCell1780 : ℕ := by
  run_tac
    let w := short (thin 10 0xa0251c8194e8812b288654e6d75d11a35aa89d6a47cd6a95f50d316a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1576 : ℕ := Short.expand stream stride rawCell1780
def rawCell1781 : ℕ := by
  run_tac
    let w := short (thin 28 0x146950ad32955925e1404a92c096403c5555610517a20f2d243120653642cad150a078e528b2e650a204ab22194d9c929a3ccd626d75bd086af234693513acc9a1a993935ba5fd6651ed508f9a2d2bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1577 : ℕ := Short.expand stream stride rawCell1781
def rawCell1782 : ℕ := by
  run_tac
    let w := short (thin 40 0x66d960ad32a95925c1404b72c0954a0c51c078a94b215d524406ab084a604a4d079528802b10b8534e70aca039422f443c5a483e40cab4859502a14071ca5365ccac44094844329b392574799a34edea39f4d4d36baca8435bce3ea9799d773c9a8aa275113434b2726834bfa8ca3da591f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1578 : ℕ := Short.expand stream stride rawCell1782
def rawCell1783 : ℕ := by
  run_tac
    let w := short (thin 10 0x15925196920e8e52b32e654c8a5ad14bb5a28d6aa4e4d6a97f50947b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1579 : ℕ := Short.expand stream stride rawCell1783
def rawCell1784 : ℕ := by
  run_tac
    let w := short (thin 35 0x28d2889ea5e2b4ca45649765012d8b0256a8315501e2952c85295610ac4015839c28a80e508bd1099692099032b1216544a850a47294297329910251910ca5ce494b1e668e452d6271f5dbcceb39e4d6852ed60a35a891a34ea89d564d0d2c9c9ae52fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1580 : ℕ := Short.expand stream stride rawCell1784
def rawCell1785 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 771)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1581 : ℕ := Short.expand stream stride rawCell1785
def rawCell1786 : ℕ := by
  run_tac
    let w := short (thin 10 0x16825199c20e9242b255a84e7d35d15335a6476aa528d68a25a0aedb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1582 : ℕ := Short.expand stream stride rawCell1786
def rawCell1787 : ℕ := by
  run_tac
    let w := short (thin 10 0x184e51969a0e2a043324854e76f5d2f335a2a66aabc8d68a51a0944b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1583 : ℕ := Short.expand stream stride rawCell1787
def rawCell1788 : ℕ := by
  run_tac
    let w := short (thin 28 0x2ed9512232955a65e309ca95a09649185554910537420f2f44305a6834ce10d16920790328b216508a810b49214d2ad41aae2d6276f5bcfa6af5e669254cd4d91da991a35ba89d664d0d51791a294a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1584 : ℕ := Short.expand stream stride rawCell1788
def rawCell1789 : ℕ := by
  run_tac
    let w := short (thin 40 0xaa89612232a95a65c309cb75a095533851d230a919621d89d406a48848d390499aa122b7431100536150acc499426e843c5e883cb4d0b19c2102d240720653642cac15020892429a55a8755c5a3128b4327068d3b7aca7d35b905b49a1fd7641ed08a99a1323b4b234683513a8c9a1a5af2341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1585 : ℕ := Short.expand stream stride rawCell1789
def rawCell1790 : ℕ := by
  run_tac
    let w := short (thin 10 0x15a65197a20e9032b321654c7d9ad155b5a2a96aa468d6aa2750934341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1586 : ℕ := Short.expand stream stride rawCell1790
def rawCell1791 : ℕ := by
  run_tac
    let w := short (thin 35 0x5db2894625e488ca4569976c272d968256cce15548c2946588294910a95ba1885428b126509ba10997a2092d3430670844b490a48194290b29854081a490a5956a0b57168e3ecd6082dadd0feb320f6a8556d60aa5a8af334e2a6696c8ed2c8d1ae544ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1587 : ℕ := Short.expand stream stride rawCell1791
def rawCell1792 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 778)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1588 : ℕ := Short.expand stream stride rawCell1792
def rawCell1793 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 779)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1589 : ℕ := Short.expand stream stride rawCell1793
def rawCell1794 : ℕ := by
  run_tac
    let w := short (thin 10 0x244651b7420e2d343267084c80dad31135a6096aabccd68a99a0b23b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1590 : ℕ := Short.expand stream stride rawCell1794
def rawCell1795 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 781)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1591 : ℕ := Short.expand stream stride rawCell1795
def rawCell1796 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1592 : ℕ := Short.expand stream stride rawCell1796
def rawCell1797 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1593 : ℕ := Short.expand stream stride rawCell1797
def rawCell1798 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1594 : ℕ := Short.expand stream stride rawCell1798
def rawCell1799 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 797)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1595 : ℕ := Short.expand stream stride rawCell1799
def rawCell1800 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 805)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1596 : ℕ := Short.expand stream stride rawCell1800
def rawCell1801 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x487712409a67ba1c76fe9c795d4c4620d44e8710baac27c434dd5bb0000000000000000000000000,5), (0x5400048005bf20a480000146400116d9db0e8b11083bf482e11d6b6a128e776775dea43520,6), (0x4c00c000704400c00090000000000,7), (0x187640ede49d1333800000000000000000000000000,11), (0x74189c692a6b0b20a33374b4dac825a52b472c7aabe4c444026b4030000000000000000000000000,13), (0x5ab7ed8375d4cac779cec79abce43e41c0f91ec488f877eca81589d685100d2eb63f05644297ec4c,14), (0x81cd770015a32b4549413851b8eabe0fb5e393ad3c3a9e3b6d3cc80600180700002400003c000000,15), (0x3000044000780000200e00200001182b633f7d0576e5329995551aae4ce7ceee66108027b9da62e,16), (0xae080819b63dad6b9180323ac392260188034d79b0acb64c66f4d208800004400002e00000000180,17), (0x3441018357045a0dcba0358b82b40abcba6aeef2ad23b29c7bb9baf482e3acd3818c6713297ae1e9,18), (0x95803a0b500000a002cf00011100020122b11400d8013076e000015000e005800a800005848065e0,19), (0x3ba0102600001bef871eafc98b2c4cf0233d9b2a5cf60ccb002c0a9e44000000,20), (0x1000c04000c80200180c0019748c003800f03320d801a0400080120900004a94e830c00000000000,21), (0xc0ddedde4a0dda242d80e0a9ddf044b8806d00006800005c000580004c00f00a002000f001706ba0,22), (0x46ad61d61c1a6119fa770c51c354f49eb48d498f292cf39eee7b128473c713314af90873d596861,23), (0x78000000000000000000000000000000000000002400d009c9944a5c41d,24), (0xce933e4002a927a04848fa0300011000000000000000a8000000000000000000a00000000900000,25), (0x6ceab897791af0700009b8187b5c0000000000000000000097f5d20a60627de20e80600334e000b0,26), (0xd17ca1a4ee961d02354292adbd262831ea4c9ebea0aabd06084862b8603c5a539832c634b8d6c4fd,27), (0x165c66748658,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v204 : ℕ := Short.expand stream stride rawCell1801
def rawCell1802 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1597 : ℕ := Short.expand stream stride rawCell1802
def rawCell1803 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 467)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1598 : ℕ := Short.expand stream stride rawCell1803
def rawCell1804 : ℕ := by
  run_tac
    let w := short (thin 10 0x19025185520e4c443294684d34dad2b235a52e6ab372d6a6ada0cc6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1599 : ℕ := Short.expand stream stride rawCell1804
def rawCell1805 : ℕ := by
  run_tac
    let w := short (thin 10 0x18d251cad14e31943275084e8335d150b5a2886aacecd698e9a0b37341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1600 : ℕ := Short.expand stream stride rawCell1805
def rawCell1806 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x8258c4b98d110210c6d9006d36b1ee58e3e02b1aee0a97a3372dcd40000000000000000000000000,5), (0x740000c0077ac04f40000157500138eb184e2579ee6e73195c0b28c793e178b491d27b895e,6), (0xc000c06800f000a0000000000,7), (0x1a4659725d04f8a6600000000000000000000000000,11), (0xc1231a5cca71384b98fc8dc7b013cf28466d0cc45d823e201ed4c0b0000000000000000000000000,13), (0xf2e07b81cd33c416d2e5e29639e6612cb6b8a09a765e03e63b0928ae490f7a0ad84531710d6f4168,14), (0xcf52709fce82caf3e0c11c42268f2b32ad9dec7151ef1e9aa18e6e0380000680001400003c000000,15), (0x240001c00003a0903600001d01398f59098f8e1771ecbee253483a06230284d2c8595aad0c,16), (0x526d7bf160f413ede9d0914182d644e1161a28f7cbb1ab1b6ba4c5c800031c00003000000000360,17), (0x4841b3017003100ce120f67d64b412648248be8696822c18157893ecd5019dd0b62d5c1c54119c3a,18), (0xc3012e5010c0010000c000006d80040124d92800d801801000000110008006c00e800006736021e0,19), (0x1ee0381000000a95e553cbb0c30d152550f55f06064bde2e0ee8f53200000000,20), (0x6001003000302a0024020005eacc003800b01c406801006c005020068009096a247b200000000000,21), (0xa9c68a8bb24b50b94d4ef4d335e35cd1c1808000300000240005000064000814000400d000a04200,22), (0x6e4bd2ca05739eb49516f813e311b1a09b529a51349ab166daf95bd17605cd3699d960b613ac31d,23), (0x30000000000000000000000000000000000001900c00a024278c3011015,24), (0x9d24bccc0015c2e2b8b6eaf3d00015000000000000000a0000000000000000000e80000000700000,25), (0x2e060f1149bf6a000005801ce5e0000000000000000000004475440e9ca4690dda83400720800163,26), (0x4d236f71349d5cbd12be7a1774d2426a94c6016e1bae68b9b4636d273e699a35cbbef8b82150409e,27), (0x3b4f04ddbb18f20aee,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v205 : ℕ := Short.expand stream stride rawCell1806
def rawCell1807 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1601 : ℕ := Short.expand stream stride rawCell1807
def rawCell1808 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 459)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1602 : ℕ := Short.expand stream stride rawCell1808
def rawCell1809 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 462)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1603 : ℕ := Short.expand stream stride rawCell1809
def rawCell1810 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 464)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1604 : ℕ := Short.expand stream stride rawCell1810
def rawCell1811 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7a0b23760a1579151537b8a2d035d3c056d005467071347c8e54420000000000000000000000000,5), (0x7800078006762041000001e00800d6a22a70d59f3244515e2a0b921f5aaeec6454deb4b739,6), (0x2c007801101800900020000000000,7), (0x2c0a22ed2aeb2681600000000000000000000000000,11), (0x57a48f37a15b66950a590c4632f3a74794d765ecee2c00bc18158160000000000000000000000000,13), (0x7452be80972ac37e8f23b1a5a1eed9d0dc8a5b360de29d64516ed5964ee7c01d53ae242b86d3bb67,14), (0x5150962ac2c5abd50c2718cb07bddd9460d31eca6627bbd11ab6460a801300c0004800003c000000,15), (0x440001c0000400000e008040000101a3415b00e8f43dd76aff47453831d070078e80fb3c345813a,16), (0x310540e469eda2d11c76807d814efdd55e5664f2698931f3841ca572800095c000010000000002c0,17), (0xda8049826704940b23c0c5537c681918a0ef3e6c8d62534e8e122ce58c28bf60a036840e7693e45c,18), (0xe941484bb978010003bb00007e801800793aec00e000f01f600001100340010003800000caf02aa0,19), (0x25c0702a00000935fb29210c3657a4a5ec0423330e629ba7b3177c1270000000,20), (0x5001105800b004000004001c3008001800a01440f000700400e8200a00143d182ab1e00000000000,21), (0x3172d6491d7dc70406a45527229657a40089000058000040000780004400d81e005400e000b03720,22), (0x2f712d449805d8a90cd7ac374545758a42579e47bcb49621ced69a28f4400eebdf9f95a6ca78cd9,23), (0x4000000000000000000000000000000000000801000a029a3b40dcb013,24), (0xcb0b89cc0062a1d1f4f0557120000900000000000000090000000000000000000880000000b00000,25), (0x5fd36ab279c0a0000147802703400000000000000000003dc0576045817bc707b02e007716002fc,26), (0xa4b579cde62e89bb440e4680a8814d16fd704f2f11500dd235670260dcd4b90be81757c40037902e,27), (0x4e5d16e0d402f3dcbdade12c,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v206 : ℕ := Short.expand stream stride rawCell1811
def rawCell1812 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1605 : ℕ := Short.expand stream stride rawCell1812
def rawCell1813 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 456)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1606 : ℕ := Short.expand stream stride rawCell1813
def rawCell1814 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc0a2a34549273274e0692618c2b049b94a0e97624d8b4c489c975fe0000000000000000000000000,5), (0x1c000300025180ed400003488800b9db2c3862747122c474b0158c45a3e23e859eebd9266e,6), (0x1c002800207800800080000000000,7), (0x1ef6d7308ef9d32d600000000000000000000000000,11), (0x641683af9634dd8acd491a27bc12f03e5ac44fc0a646e45c11c781b0000000000000000000000000,13), (0x146d78828800140dbfd07358302bd42b8017528f4cc04964c750304e84d185159c50c8045e446d28,14), (0xeae376daae2d64d72707d46a244bb3e7843316227450713f671a1400000102000058000022000000,15), (0x50000400003800001e0383000001b45ee9557a71601e9912daaec80895a4d4cf8e2a1465e022dac,16), (0x44ac951dd505384d639637b14ca58dd50855bb5719867cdf3a8ed1bb800019800002c000000001c0,17), (0xd2c00b818c027a06054047a4be1008bdb1446fc3366aab396ceb2d5cb80894754e5f679e24e40f57,18), (0xee814067c668004000820000ff0012009917d4003801b0030000004001400180080000022a100280,19), (0x19405832000011badebd44e7149eba1c64150a68e971f266440b94e948000000,20), (0xa800301400502400780c00313dc00078000036e06801900400c82a028015241fc7c8a00000000000,21), (0x75c65682a1d0b45a9306c8caed7da41c1000000e00000580003c0006c0020140068006801d05820,22), (0x108cd7618562a13ad907587790ae72f5a0c801e51d64291c83584feceeb57a1000a05e2dd97d489,23), (0x4c000000000000000000000000000000000000701c0058126571488480b,24), (0xcea4d96400f70ca59da5aba0c00009000000000000000b8000000000000000000c80000000d00000,25), (0x17411c11eaa10800000660018d1000000000000000000003da59fc042c8a9a36eb01000090100247,26), (0xf3ca48732b3a6dd811e31448f1ee1c8298b6d11a9b90101c70852169c31d0a7cd12e1593d4e818a2,27), (0x2c905e00062d7a030f03d666d35c,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v207 : ℕ := Short.expand stream stride rawCell1814
def rawCell1815 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1607 : ℕ := Short.expand stream stride rawCell1815
def rawCell1816 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 438)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1608 : ℕ := Short.expand stream stride rawCell1816
def rawCell1817 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 442)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1609 : ℕ := Short.expand stream stride rawCell1817
def rawCell1818 : ℕ := by
  run_tac
    let w := short (thin 10 0x1774a1d0094ea792b27ba84caa35d173eba4b8d6a9cfae939750b15ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1610 : ℕ := Short.expand stream stride rawCell1818
def rawCell1819 : ℕ := by
  run_tac
    let w := short (thin 10 0x14e8a1cf994e3664334f254cb035d2606ba2e7d6ac4bae939f50a72ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1611 : ℕ := Short.expand stream stride rawCell1819
def rawCell1820 : ℕ := by
  run_tac
    let w := short (thin 28 0x60229097251542cae29d1495dd2a4e4e555419051c7a0f9c02b13e6536804ad1b6a079f928b3f8508d990b53c94d3dd41a8cdae0b035b9546af4c0d525cfacd2e359a60ebb2e0d66993ad189752a73ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1612 : ℕ := Short.expand stream stride rawCell1820
def rawCell1821 : ℕ := by
  run_tac
    let w := short (thin 40 0x145d6097252942cac29d1575dd29498251dc9ca92a5a1d63e406a0c84988104b2721295f2b13205366e8acce714238f43d38053e7ccab50095036d4073f25367f0ac1b3208a7929a7ba87519b5313cea329bd4c581ac8aa35ba3dea92cdd76955a88b9f5125c6ab4c1d425c1a8d32755b12ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1613 : ℕ := Short.expand stream stride rawCell1821
def rawCell1822 : ℕ := by
  run_tac
    let w := short (thin 10 0x142ca1ce014e9f92b33f854d1bf5d154eba2e2d6a983ae8b8350a64ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1614 : ℕ := Short.expand stream stride rawCell1822
def rawCell1823 : ℕ := by
  run_tac
    let w := short (thin 35 0xc045091b0ae25c94450b2b6a74559774a6a60955727294a968294190acaf9589ba28b39c508e3d09ce01499f32b1402544db50a4fc9429fc2986cc81a9e4a59eea0b466d4e8dfae11ef5d966eb34aad68553ae0b8b58a606ae2e7d56971aad3075e1706a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1615 : ℕ := Short.expand stream stride rawCell1823
def rawCell1824 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x45f42b2ddc09b8ebbc254a4edd2dcabaf48b94e8dcc4d413dc797270000000000000000000000000,5), (0xc0000800be30096c00001b77000723a96d1a2130e74a6292edb88d34bc16f952346cc9f67,6), (0x78001001c00400c80050000000000,7), (0x1e29e5012547381f800000000000000000000000000,11), (0xda4ab4c931629189e285ddf15129eb02e7b06c2709ea6abc16e58000000000000000000000000000,13), (0xb2158a005ca8421c3b70dfb70a554b1ca5cc225ab850bd1aa72a1879dd946f9cc0d7b627289533b7,14), (0xa1a12bae84a35a19ae17c7938199c28c54eeb197c257b39098bf5a08800c0000001400002a000000,15), (0x5c000140002000003001814000013dd32c2cee0f00ac7612401e031dd60638de99063d9956dbfd0,16), (0x8f27744c76400ba93604676184ea204a25695730b3b1251e0966d650800030400001e00000000320,17), (0x7b40e282640446049c206b8658b0166262c72f1d52ae44db91f3949301e3e9a5413774e8b52e5b6d,18), (0x79803adaeb580050002e000192000d02357b6c00d000302d6000009001c002400e800004b6805bc0,19), (0x440c81e000008caf78db1cc85b870238e02e0920137abadb5c0d8a1e6000000,20), (0xe001603400881a00000a00125cb800e001c00380c0019040000824030004dc64102ae00000000000,21), (0x75bb42520e51614d65a47b509c87d87a019880008800002400058000540078300028007001b03d40,22), (0x39c2720917a192f3073186450237b42d594cd0d902603c2fb6e7b3bf5e0deb49b34f8a47281862,23), (0x10000000000000000000000000000000000001007400880524b92b6ac0c,24), (0x8147608800c8a82db39d977670000a00000000000000018000000000000000000100000000400000,25), (0xb9cc862802893200001e282be5a400000000000000000003dd49540c4bd602dd960060006e400219,26), (0xc2a417a9ed84e56d570299bd23054de18cbf6683275bd6cdc450ab99149179f29213a2cf2591e4dc,27), (0x5a39581910787007819c07af7282a14c07e56c1e,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v208 : ℕ := Short.expand stream stride rawCell1824
def rawCell1825 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1616 : ℕ := Short.expand stream stride rawCell1825
def rawCell1826 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 435)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1617 : ℕ := Short.expand stream stride rawCell1826
def rawCell1827 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x86bb373f680177bdba4e57a0fe0142697035a0a763d7c4976e867860000000000000000000000000,5), (0x1c0001000c2b20c6400002fca801670aedb274336912af4229f94a2758b86ae884c2302a06,6), (0x4c006801a00c00f00040000000000,7), (0x11c20d9861665702e00000000000000000000000000,11), (0x75f935cc8720558dea4b729cd1c9d10c69935503348e053c1b5740d0000000000000000000000000,13), (0xdaaf278138768a70ccc59a50a0cab0f796de69d28f54c0221068d80ab996175098de141ade31ed92,14), (0xdce23cb12eb3cb7dfac416b74ba022d99642846a0162a8b6e935400e80030100004c00002a000000,15), (0x44000780005000000202832000016ac2e4e098399b5b0f68f4dc0a7c0d33658bf1c9261143a23ce,16), (0x6554291bbe7482a51f0eb483b4acb8ba80845fa801a1a449298dc3e8000029000000200000000280,17), (0xcb005c003c054a0d57a030741b841e050f672c0578002b95841f816bf5cf4ce29aa2b84ec9b919f6,18), (0x9f01ebc6c4f00190033e000192801a003933c400c0014057a00000b0030002c000800001cfa02e80,19), (0x4080581a0000102dd4734d9cb2c7e69ef4b77058a5168eb2d133b09bc2000000,20), (0x9801d008009814003815002c65200048000041402000b04400c80a09800ea865ed53000000000000,21), (0xdbbcd0c66f4b43b931bc74024421517100e380005000006c000040006c00603a0074009000d05b00,22), (0x3406b30682b5e6c92cc68c7d4842bf082bd0f6d50e6d6ae36a15056cc63e03a8dacc590b8888d42,23), (0x480000000000000000000000000000000000007034003833b83370e2009,24), (0xef86140400161ad32dd6e8ed00000b000000000000000f0000000000000000000f00000000500000,25), (0x8505dae2c34a7400001af0384834000000000000000000016c00e606f69e188d9503a0078350033d,26), (0xad219a14283ef6b9b0e5cbacaca41440f3b41904e5a0cbaa55814479dc469ea4e575ee232b89e1f3,27), (0x745b6a34bb852006040e5e4c049890009ed907c18fb3,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v209 : ℕ := Short.expand stream stride rawCell1827
def rawCell1828 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1618 : ℕ := Short.expand stream stride rawCell1828
def rawCell1829 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 431)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1619 : ℕ := Short.expand stream stride rawCell1829
def rawCell1830 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xa5f5556f07f25ef68e35ba1902262debc158588198cf2e3bcf12cc60000000000000000000000000,5), (0x3c00058009158000c000031d78011b5a3ab11bb6964ad8b407deebf1a3c10f4ba9ba01e50e,6), (0x4800d800203000c001a0000000000,7), (0x1bd4d78b44857dc600000000000000000000000000,11), (0xc4de56bd486cb817c4fddf2b7aa26eba41203f0f01f681741361c050000000000000000000000000,13), (0xe95bcc8249e5c7e38fba2c96a4888664defde89818f8d0f0bee89a673410d99a4cbde3762084a366,14), (0xca36ccb540c737a5e6f6a3590bf619a5aabdc6ba26589aeba8aed402800f0780005800003c000000,15), (0x400030000080000140483400001a15c5d7614240b1544826706de0147073a575ec98ed2ea4773e,16), (0xc9547692245aa4206733e48de246b32019c807a03f6ecf1a6c5eb030000d60000024000000003a0,17), (0xb806682ab05f0090a00d530abd011459aa6619c0ae6c818ea0961ac68b9319e836e04328b88d9fe,18), (0x9d0091142a4801a0035b0000cd801704b8172400500070106000017002c005c00980000391d04a40,19), (0x2f60c81e00001c0874f24f094610236e405e94b09d986baf7d550376da000000,20), (0x6001b010001802001c07001e58a400b000c05520c00150400058280e001c02784c62200000000000,21), (0x588a81d8afbf2f21f970822a9ad26c1e014e80003000004c0002c0003800e8160074005800c01c00,22), (0x26b56b04b352d000524b7736712deeeb080350ab685aa41ed86c3e5ab95f1325f5a92e0df97d92a,23), (0x80000000000000000000000000000000000019020000806dc12ecac40f,24), (0x452d1ca4009ca0e9bde0d504f0000d000000000000000b8000000000000000000e00000000800000,25), (0xbe95185a62872a000011683706ec000000000000000000002908ce0508041b43d00380059ad001b5,26), (0x55c87b7656ab22d36acd7f5f1ec1bb56cc573322f71f9f47c42f1b1f3c33196694c3526028305147,27), (0x155a481bac154b89890094066e530083a78185ebc1d0976c,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v210 : ℕ := Short.expand stream stride rawCell1830
def rawCell1831 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1620 : ℕ := Short.expand stream stride rawCell1831
def rawCell1832 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 425)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1621 : ℕ := Short.expand stream stride rawCell1832
def rawCell1833 : ℕ := by
  run_tac
    let w := short (thin 10 0x12e4a19c7a0e9f32b340254c9df5d25aeba4b1d6a981ae8b9f50a5c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1622 : ℕ := Short.expand stream stride rawCell1833
def rawCell1834 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2c198426b0cb05ef2d325ba5e20eaf4a8a7e26c9e83cb3b205674b0000000000000000000000000,5), (0x5800044007e12097000001f7500056907d70b3b83a77721bae8cdd0ada8e56ab04470ed98c,6), (0x74007800804800b001d0000000000,7), (0x26d8f8f820d63ba4200000000000000000000000000,11), (0x7929637230aaa326379aea4d11b9ea3ced2b8e1e4d6198c004954130000000000000000000000000,13), (0xb22cb400a0a3928caeece9dc370ee913eecbe86abb65d610e9f3f21ac872619179bf8730cce948b7,14), (0xd9c2e3390a5e8ca2c81c8a708a30749f26cca790eecca0c81a40b60000080140003000001a000000,15), (0x4800020000500000280301c000007e5f5574bafd6882012eb2b65ce11fc05635747b02a08befba4,16), (0x3b392272121cdc221b2b0517d60fbd22ebb629994b356a4ef3c81cdc000075800003000000000240,17), (0x1240d7808102da0d29a03b754d6c0abaea9bcfa76d8c200f9d6010c40f60429540b8d65223634ef7,18), (0xd64041c0422801c003c900003280070125813c00a001a03b2000003000c002c00e800002b5203fc0,19), (0x41a0b80a00000a6bc3dd005daa4755ccf643b2ab2cf3b39ed8cdf1be02000000,20), (0xb000e04800a0000054080002ac100058014013002001b0180000340b001496c78ab4a00000000000,21), (0x2db5e96e689e2353df7dc913226e9dccc18980005000004c000200005c00481e0060005800c00600,22), (0x249ad990704fbad06aac1dc3ba18bee002dade9189c955104127669e8b8605ac5f08044311d658c,23), (0x20000000000000000000000000000000000000004c005037a9eb5d2e415,24), (0x5b580860000c53a9f8932853a0000b00000000000000050000000000000000000b00000000900000,25), (0x35b1dbf1db32b0000005e826b1cc00000000000000000003aa0b040475e1b58535016004a04003d8,26), (0x2d2c45e49190929a71121762e90370472e8aa953e6101f738c13bed0f09804329646fc2cc8a0427,27), (0x3db27b403d8002e6bdb121300ae09474402e381804435484d18dd,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v211 : ℕ := Short.expand stream stride rawCell1834
def rawCell1835 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1623 : ℕ := Short.expand stream stride rawCell1835
def rawCell1836 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 420)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1624 : ℕ := Short.expand stream stride rawCell1836
def rawCell1837 : ℕ := by
  run_tac
    let w := short (thin 10 0xf50a1c4120e84d43314884d5c20d4d535aa106aa84306a939a0a0f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1625 : ℕ := Short.expand stream stride rawCell1837
def rawCell1838 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x9f85d386206ac08bce07a36dbaa9d3ce2ea6a2115872ed959977ce0000000000000000000000000,5), (0x100002000587006b4000023a5001b1d377162f26b31c0373827087cb26595b0e73d5bba643,6), (0x4800e801705c00a800b0000000000,7), (0x1454307991f59c8b800000000000000000000000000,11), (0x938ba7557690f34aae708e1b64a7c8395e07d69d2767582c0e50c170000000000000000000000000,13), (0xf5ece6829886cbc2d01c2725cdc06421205b34c7ee7269b8b0cb31eb8e6049a0a3d618f7b188f370,14), (0x8f7670ef0703847179bb908cb7e946d2fa5112fef5b26f209a10780280030180006c00000a000000,15), (0x4000140003c0000260400a00001151a0d9eba5ea0dd26160d88a35e4c8bab16f64024669554641,16), (0xdb7197d17df6b8981bb07cd297bd0985b8fd6a810cde611b4f496502800004c000018000000001a0,17), (0xa4415102a406c80ab560e347d3a40592f2e9a49eac4582bcf2def879104f6b7dbd5bd9caea4c83a5,18), (0xb200bdc4874000f0010d00003a001903f805b0007001700220000130016002c0020000067a404520,19), (0x16007028000001ac6ca60246c710f1d829b304870603b5920e80e2b128000000,20), (0xd800000800581200541d000aadb800c800902a00c000603000980404801b4dbc3e70c00000000000,21), (0xde5272b87bab59895dfbf5936a4bb41bc10b000098000078000000007000d036001c008001d07400,22), (0xcc8c6adc3ea57914fc04cd4b0c247fbd8564349b991d224a83b7bd325db58f4bca9e5ef297382a,23), (0x60000000000000000000000000000000000001e04400581ef391a32b400,24), (0x8e7a7d38005f0faa189b2f0c60001700000000000000018000000000000000000d00000001900000,25), (0x9d6221e90da80400001eb8081780000000000000000000011789c80bc1a304fdc58360066d900038,26), (0x998e6ade2ead643c938332e57a35821051a2f6662859d00e9be1fd89ee4ae71e91da55b539958a08,27), (0x20d90cc605c20a4c150fb680a7a605860f57d402e09e01c98b8a3740c0,28)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v212 : ℕ := Short.expand stream stride rawCell1838
def rawCell1839 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1626 : ℕ := Short.expand stream stride rawCell1839
def rawCell1840 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 261)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1627 : ℕ := Short.expand stream stride rawCell1840
def rawCell1841 : ℕ := by
  run_tac
    let w := short (thin 10 0x2c4a19cd20e47d43303084dbb1ad1b2b5a71f6aaf16d69ec9a08b1401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1628 : ℕ := Short.expand stream stride rawCell1841
def rawCell1842 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c8a51d2514e46343286884cd11ad194b5a3576aaf52d69e71a0bc5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1629 : ℕ := Short.expand stream stride rawCell1842
def rawCell1843 : ℕ := by
  run_tac
    let w := short (thin 10 0x2ae6519e0a0e7db4328c684daa5ad38bb5a3296aa28f069ea5a0bce341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1630 : ℕ := Short.expand stream stride rawCell1843
def rawCell1844 : ℕ := by
  run_tac
    let w := short (thin 28 0x480950cc32959525e55cca97229654fe5560cca518e20f9462b0782836928ad1b42073a340b4e0509f6d0b231a0d43441ad40d61aa5ab9a234f717692652d4cd5da9b95b5b3606a66b8d5051e02bd4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1631 : ℕ := Short.expand stream stride rawCell1844
def rawCell1845 : ℕ := by
  run_tac
    let w := short (thin 40 0x596960cc32a99525c55ccb77229548fc81e9fca90fda1d8782870665489e104c6d152392430722835f290ca0c20231c43d28c53cf050b5251503684067468369c0ac3eda0846341a868875a81a338234337268cd52d48d11ab898c097d36b6eaed08ca5a11abb4b72b6826c0d0cd71a58a3c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1632 : ℕ := Short.expand stream stride rawCell1845
def rawCell1846 : ℕ := by
  run_tac
    let w := short (thin 10 0x198a51cf194eaa22b27e084db81ad006b5a3176aa6b8d68cf5a0b93341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1633 : ℕ := Short.expand stream stride rawCell1846
def rawCell1847 : ℕ := by
  run_tac
    let w := short (thin 10 0xe2e51aca94ea702b354454cd39ad00035a00d6aa6c0d68d71a099eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1634 : ℕ := Short.expand stream stride rawCell1847
def rawCell1848 : ℕ := by
  run_tac
    let w := short (thin 10 0x195251ca314e3a34334e054db39ad17935a0006aae56d68d81a09ae341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1635 : ℕ := Short.expand stream stride rawCell1848
def rawCell1849 : ℕ := by
  run_tac
    let w := short (thin 28 0x1b09505c52958b65e32a4a938b964a2655613ca554a94f9cf2b128c535654ad20220736840b546508e8d0b53814daa229a5d6d61b39ab9a734f2f2692000d4c035a9b7535b3676a667cd51cada29b0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1636 : ℕ := Short.expand stream stride rawCell1849
def rawCell1850 : ℕ := by
  run_tac
    let w := short (thin 40 0x28b9605c52a98b65c32a4b738b95556251d44ca942615d39c28709e54a0cca4a129529a52b0740834e450cd2d942a952bd39e53e518ab2ca9504044066d0836a8cac1d1a08a7029b544574bada3182b4300768cd9cd48d39abb54b493446b666ad08001a1006b4b6ea6826ced0ccf9a5b95b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1637 : ℕ := Short.expand stream stride rawCell1850
def rawCell1851 : ℕ := by
  run_tac
    let w := short (thin 10 0x194a51d2814eaa32b27e284dc65ad00435a3026aa6ced68cf9a0b86341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1638 : ℕ := Short.expand stream stride rawCell1851
def rawCell1852 : ℕ := by
  run_tac
    let w := short (thin 10 0x18b651ce794e36843354654db91ad18235a0086aadd4d68d9da099f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1639 : ℕ := Short.expand stream stride rawCell1852
def rawCell1853 : ℕ := by
  run_tac
    let w := short (thin 28 0x34d950bc529695a5e316ca9652964a0a554965051e3a0f39043139e536940ad3dd20740440a852808da10b55194d3f141acdad61b91abb8cb4f304692010d4cc09a9b7eb5b3516a6e2cd51ba9a29b3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1640 : ℕ := Short.expand stream stride rawCell1853
def rawCell1854 : ℕ := by
  run_tac
    let w := short (thin 40 0x52a960bc52aa95a5c316cb765295555a51d414a9118a1d85c2864b284a13ca4c55152375430efe834e810ca0d2023c743c72083e73cab5281507ba4068088350a50c1b4208aa329a7e28759b5a317cb4331168cdc8d49c65abb6734934e6b6dc0d08021a118134b6fd6826a2d0dc59a5b75341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1641 : ℕ := Short.expand stream stride rawCell1854
def rawCell1855 : ℕ := by
  run_tac
    let w := short (thin 10 0x295a519c820e40443285284c36e0d18535a3236aadfad68d45a0b8b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1642 : ℕ := Short.expand stream stride rawCell1855
def rawCell1856 : ℕ := by
  run_tac
    let w := short (thin 35 0x69b28a9225e2f14a4a56976c5b2d994a56d569555052944628289650a9baa183a040a834808f1d099c82099cf2b14a0545ee90a2022024294186d081aa8ca59f8a0b66d68e1b7061b39ad9a73536e06a8614d60c8da898234e008696604d2dbf5ae1a8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1643 : ℕ := Short.expand stream stride rawCell1856
def rawCell1857 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 796)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1644 : ℕ := Short.expand stream stride rawCell1857
def rawCell1858 : ℕ := by
  run_tac
    let w := short (thin 10 0x18e2519e120e00043273484cbddad1a435a6ed6aa6aed68d95a0b8fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1645 : ℕ := Short.expand stream stride rawCell1858
def rawCell1859 : ℕ := by
  run_tac
    let w := short (thin 10 0xd0251d1e14ea4a2b200084c01dad19835a3486aa652d68d5da09b2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1646 : ℕ := Short.expand stream stride rawCell1859
def rawCell1860 : ℕ := by
  run_tac
    let w := short (thin 10 0x19865198e20e3c143349454cc15ad37935a3306aae2ed68ca5a09abb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1647 : ℕ := Short.expand stream stride rawCell1860
def rawCell1861 : ℕ := by
  run_tac
    let w := short (thin 28 0x19c950c73294b8a5e330ca93409649ee554e70a51faa0fa952b06388368f0ad4e794794628ab2a508f050b52514d00041ad1ed60c15ab803b4f6f2692660d4cd21a997935b0006a601ad51c5da2994b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1648 : ℕ := Short.expand stream stride rawCell1861
def rawCell1862 : ℕ := by
  run_tac
    let w := short (thin 40 0x267960c732a8b8a5c330cb734095550a51d3dca940d95d85428673854a1e0a4a111523a443134a534e490ccfe9423f543d52a53cc710b51e1509cf28728c535654ac1e0a08a4a29a000875a3da335db4335868c60ad4801dabb823493726b664ad08cc1a11a434b2f2682000d0c035a5b8bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1649 : ℕ := Short.expand stream stride rawCell1862
def rawCell1863 : ℕ := by
  run_tac
    let w := short (thin 10 0xbfa51d6014e5952b33c654cc45ad00735a3066aa000d68035a098bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1650 : ℕ := Short.expand stream stride rawCell1863
def rawCell1864 : ℕ := by
  run_tac
    let w := short (thin 10 0xb8a51d4a94e9462b2b2a54cbe5ad177b5a00e6aa5e4d68001a0806b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1651 : ℕ := Short.expand stream stride rawCell1864
def rawCell1865 : ℕ := by
  run_tac
    let w := short (thin 28 0x181950ba529578a5e1714a92fe96422a556170a51cf20f3c743152a536b00ad1c82079cf28b4a050a518ab2ca94d9e329ad48d60be5ab988b4f2ef69201cd4cc19a998235b0086a6604d50bc9a2800341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1652 : ℕ := Short.expand stream stride rawCell1865
def rawCell1866 : ℕ := by
  run_tac
    let w := short (thin 40 0x27a960ba52a978a5c1714b72fe954b2651c454a93fc15d8802870b8548e70a4a039523c84306ea836694accef94239e43c78e83ea54ab56015039040739e536940ac4a314859529b3c6575a91a317ab4332168c5f2d48c45ab982b490076b65eed08039a118334b304682010d0cc09a5979341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1653 : ℕ := Short.expand stream stride rawCell1866
def rawCell1867 : ℕ := by
  run_tac
    let w := short (thin 10 0x178a519e3a0e9cf2b34a054db15ad16d35a35d6aa608d68021a0981341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1654 : ℕ := Short.expand stream stride rawCell1867
def rawCell1868 : ℕ := by
  run_tac
    let w := short (thin 35 0x30328986a5e2e94a45e29765c52d8bfa56ac9955115294ff052a170aa9e42189a528b3be508e79099e3a09a952b1580544e410a4e7942a5029928c519654a5cf194b6a468ed8ad60c15ad803b532f76a85b4d60d75a8977b4e00e69660cd2cc11ae004341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1655 : ℕ := Short.expand stream stride rawCell1868
def rawCell1869 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 796)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1656 : ℕ := Short.expand stream stride rawCell1869
def rawCell1870 : ℕ := by
  run_tac
    let w := short (thin 10 0x192251a3020ea3c2b278484cc85ad1a935a6e66aa660d68d21a0b76b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1657 : ℕ := Short.expand stream stride rawCell1870
def rawCell1871 : ℕ := by
  run_tac
    let w := short (thin 10 0x18e6519faa0e31c43347854cbd5ad36a35a3526aade4d68cc1a09a4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1658 : ℕ := Short.expand stream stride rawCell1871
def rawCell1872 : ℕ := by
  run_tac
    let w := short (thin 28 0x3759513cd29574a5e31cca9648964ab8556200a53d020f39e4307ea8351810d1e3a07a9528b580508c710b51e14d3c241a149060bd5ab990b4f6d46926a4d4db99a9977b5b00e6a660cd51bc9a2998341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1659 : ℕ := Short.expand stream stride rawCell1872
def rawCell1873 : ℕ := by
  run_tac
    let w := short (thin 40 0x5189613cd2a974a5c31ccb764895555451d570a911ba1d2b740710054a150a4c4995275a430790834e910ca05a027a043c73c83cfd50b2302103c740752a536b00ac18e208a3c29a784874292033943436f968c5ead48c85abb5db493586b6e1ad08d49a137334b2ef68201cd0cc19a5b79341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1660 : ℕ := Short.expand stream stride rawCell1873
def rawCell1874 : ℕ := by
  run_tac
    let w := short (thin 10 0x174a519cf20ea952b358054da6dad185b5a3396aa5ded68039a0983341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1661 : ℕ := Short.expand stream stride rawCell1874
def rawCell1875 : ℕ := by
  run_tac
    let w := short (thin 35 0x6eb28a68e5e4f34a45d2976c732d992256d5515555c29446e82a200aabad2183a440a816809e81099cf2093f54308c0844f1d0a54a942ac029863881a8f0a59e120b0a480ed36d61aedad9ac35370d6a8616d60ce5a8b6a34e352696dccd2cbbdae007341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1662 : ℕ := Short.expand stream stride rawCell1875
def rawCell1876 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 804)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1663 : ℕ := Short.expand stream stride rawCell1876
def rawCell1877 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1664 : ℕ := Short.expand stream stride rawCell1877
def rawCell1878 : ℕ := by
  run_tac
    let w := short (thin 10 0x279a51bd020e3f54328c084da21ad384b5a7306aada8d68d49a0b73341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1665 : ℕ := Short.expand stream stride rawCell1878
def rawCell1879 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1666 : ℕ := Short.expand stream stride rawCell1879
def wireM12R6S0 : ℕ × ℕ := by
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
    let x ← collect [1579, 796, 809]
    let y ← collect [1734, 1857, 1877]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM12R6S0 : Bundle.Follows s 1024 wireM12R6S0.1 wireM12R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM12R9S0 : ℕ × ℕ := by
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
    let x ← collect [1579, 1623, 796, 804, 807]
    let y ← collect [1746, 1753, 1869, 1876, 1879]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM12R9S0 : Bundle.Follows s 32768 wireM12R9S0.1 wireM12R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM12R18S0 : ℕ × ℕ := by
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
    let x ← collect [648, 693]
    let y ← collect [1754, 1755]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM12R18S0 : Bundle.Follows s 1073741824 wireM12R18S0.1 wireM12R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM12R15S0 : ℕ × ℕ := by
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
    let x ← collect [760, 771, 778, 779, 781, 782, 783, 784, 797, 805, 722, 718]
    let y ← collect [1773, 1785, 1792, 1793, 1795, 1796, 1797, 1798, 1799, 1800, 1802, 1807]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM12R15S0 : Bundle.Follows s 33554432 wireM12R15S0.1 wireM12R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM12R15S1 : ℕ × ℕ := by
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
    let x ← collect [710, 707, 705, 703, 701, 694]
    let y ← collect [1812, 1815, 1825, 1828, 1831, 1835]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM12R15S1 : Bundle.Follows s 33554432 wireM12R15S1.1 wireM12R15S1.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM12R21S0 : ℕ × ℕ := by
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
    let x ← collect [467, 459, 462, 464, 456, 438, 442, 435, 431, 425, 420, 261]
    let y ← collect [1803, 1808, 1809, 1810, 1813, 1816, 1817, 1826, 1829, 1832, 1836, 1840]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM12R21S0 : Bundle.Follows s 34359738368 wireM12R21S0.1 wireM12R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

lemma q1523 : Good s t1523 := shift hs t1523 35433481248 0x100f00587b001000109b0057d7000a0014a80057fa001800143200583a001700110c00585e000a00197c00349f000700280b00323f0012001f060031ac001d00200e0031a800030024a300319200120024410031cd00090020430031ba0012001fae0031a600180024890031a5000d0024750031db001900203f0031f900020025a2003290001e00252e0031f4000f0024cc003202001600210c00320400100028fa0032a900030028ad00321e000d00258000324800180028aa00333300080025260032ea000d0025050033b6001d003a100016ab0006003a4100127c00030036f40012fc0006003ea30012d80012003acc00130d0017003ed3001a5b0009003ad60015e2001b003aa3001a890002003b5d0013d10002003b270017f6000b00446e0017f40001003fb70013bb0003003f8e001826000b00449200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells26 : List ℕ := [rawCell1664, rawCell1665, rawCell1666, rawCell1667, rawCell1668, rawCell1669, rawCell1670, rawCell1671, rawCell1672, rawCell1673, rawCell1674, rawCell1675, rawCell1676, rawCell1677, rawCell1678, rawCell1679, rawCell1680, rawCell1681, rawCell1682, rawCell1683, rawCell1684, rawCell1685, rawCell1686, rawCell1687, rawCell1688, rawCell1689, rawCell1690, rawCell1691, rawCell1692, rawCell1693, rawCell1694, rawCell1695, rawCell1696, rawCell1697, rawCell1698, rawCell1699, rawCell1700, rawCell1701, rawCell1702, rawCell1703, rawCell1704, rawCell1705, rawCell1706, rawCell1707, rawCell1708, rawCell1709, rawCell1710, rawCell1711, rawCell1712, rawCell1713, rawCell1714, rawCell1715, rawCell1716, rawCell1717, rawCell1718, rawCell1719, rawCell1720, rawCell1721, rawCell1722, rawCell1723, rawCell1724, rawCell1725, rawCell1726, rawCell1727]
def group26 : Short.Bucket s stream stride := ⟨cells26,by decide +kernel,directPush (x:=rawCell1664) (by decide +kernel) q1462 (directPush (x:=rawCell1665) (by decide +kernel) q1463 (directPush (x:=rawCell1666) (by decide +kernel) q1464 (directPush (x:=rawCell1667) (by decide +kernel) q1465 (directPush (x:=rawCell1668) (by decide +kernel) q1466 (directPush (x:=rawCell1669) (by decide +kernel) q1467 (directPush (x:=rawCell1670) (by decide +kernel) q1468 (directPush (x:=rawCell1671) (by decide +kernel) q1469 (directPush (x:=rawCell1672) (by decide +kernel) q1470 (directPush (x:=rawCell1673) (by decide +kernel) q1471 (directPush (x:=rawCell1674) (by decide +kernel) q1472 (directPush (x:=rawCell1675) (by decide +kernel) q1473 (directPush (x:=rawCell1676) (by decide +kernel) q1474 (directPush (x:=rawCell1677) (by decide +kernel) q1475 (directPush (x:=rawCell1678) (by decide +kernel) q1476 (directPush (x:=rawCell1679) (by decide +kernel) q1477 (directPush (x:=rawCell1680) (by decide +kernel) q1478 (directPush (x:=rawCell1681) (by decide +kernel) q1479 (directPush (x:=rawCell1682) (by decide +kernel) q1480 (directPush (x:=rawCell1683) (by decide +kernel) q1481 (directPush (x:=rawCell1684) (by decide +kernel) q1482 (directPush (x:=rawCell1685) (by decide +kernel) q1483 (directPush (x:=rawCell1686) (by decide +kernel) q1484 (directPush (x:=rawCell1687) (by decide +kernel) q1485 (directPush (x:=rawCell1688) (by decide +kernel) q1486 (directPush (x:=rawCell1689) (by decide +kernel) q1487 (directPush (x:=rawCell1690) (by decide +kernel) q1488 (directPush (x:=rawCell1691) (by decide +kernel) q1489 (directPush (x:=rawCell1692) (by decide +kernel) q1490 (directPush (x:=rawCell1693) (by decide +kernel) q1491 (directPush (x:=rawCell1694) (by decide +kernel) q1492 (directPush (x:=rawCell1695) (by decide +kernel) q1493 (directPush (x:=rawCell1696) (by decide +kernel) q1494 (directPush (x:=rawCell1697) (by decide +kernel) q1495 (directPush (x:=rawCell1698) (by decide +kernel) q1496 (directPush (x:=rawCell1699) (by decide +kernel) q1497 (directPush (x:=rawCell1700) (by decide +kernel) q1498 (directPush (x:=rawCell1701) (by decide +kernel) q1499 (directPush (x:=rawCell1702) (by decide +kernel) q1500 (directPush (x:=rawCell1703) (by decide +kernel) p202 (directPush (x:=rawCell1704) (by decide +kernel) q1501 (directPush (x:=rawCell1705) (by decide +kernel) q1502 (directPush (x:=rawCell1706) (by decide +kernel) q1503 (directPush (x:=rawCell1707) (by decide +kernel) q1504 (directPush (x:=rawCell1708) (by decide +kernel) q1505 (directPush (x:=rawCell1709) (by decide +kernel) q1506 (directPush (x:=rawCell1710) (by decide +kernel) q1507 (directPush (x:=rawCell1711) (by decide +kernel) q1508 (directPush (x:=rawCell1712) (by decide +kernel) q1509 (directPush (x:=rawCell1713) (by decide +kernel) q1510 (directPush (x:=rawCell1714) (by decide +kernel) q1511 (directPush (x:=rawCell1715) (by decide +kernel) p203 (directPush (x:=rawCell1716) (by decide +kernel) q1512 (directPush (x:=rawCell1717) (by decide +kernel) q1513 (directPush (x:=rawCell1718) (by decide +kernel) q1514 (directPush (x:=rawCell1719) (by decide +kernel) q1515 (directPush (x:=rawCell1720) (by decide +kernel) q1516 (directPush (x:=rawCell1721) (by decide +kernel) q1517 (directPush (x:=rawCell1722) (by decide +kernel) q1518 (directPush (x:=rawCell1723) (by decide +kernel) q1519 (directPush (x:=rawCell1724) (by decide +kernel) q1520 (directPush (x:=rawCell1725) (by decide +kernel) q1521 (directPush (x:=rawCell1726) (by decide +kernel) q1522 (directPush (x:=rawCell1727) (by decide +kernel) q1523 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1524 : Good s t1524 := shift hs t1524 35433482241 0x14f60074e500030025460057d7000e00258000583a00190028eb00585e0013003f160031a5001a003b30003202001a003fbc0032040015003fb7003333001a003f8e0032ea00010044a50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1525 : Good s t1525 := shift hs t1525 35433482272 0x14a80074e5000300252e0057d7000e0028ad00583a001900258000585e0013003eb40031a5001a003f48003202001a003b30003204001500446e003333001a003fb70032ea0001003f8e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1526 : Good s t1526 := shift hs t1526 35433482240 0x10610074e5000800140e0057d700050018fe0057fa001c0014a800583a00090014f600585e00120029be00323f001500297f003192000a00293c003290000f0028e80031f4001800252e003202000d002546003204001a002c6a0032a900070028fa00321e000500292900324800020028ad00333300160025800032ea000d0028eb0033b6000d003e5e0016ab0018003eb40012d80017003f1600130d000f003f480017b80009003b300013d10013003fbc0017f600130044de0017f4001b003ff80013bb001300449e001826001400446e00235e0005003fb7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1527 : Good s t1527 := shift hs t1527 35433482240 0x138200587b001000140e0057d7000a0018fe0057fa00180014a800583a00170014f600585e000a0019e400349f00070029be00323f00120023860031ac001d0025e10031a8000300297f00319200120024a30031cd000900248a0031ba00120024850031a600180028630031a5000d0024890031db00190024e50031f9000200293c003290001e0028e80031f4000f00252e00320200160025460032040010002c6a0032a900030028fa00321e000d00292900324800180028ad00333300080025800032ea000d0028eb0033b6001d003e5e0016ab0006003a4b00127c0003003ad10012fc0006003eb40012d80012003f1600130d0017003ea3001a5b0009003acc0015e2001b003ee5001a890002003b300013d10002003fbc0017f6000b0044de0017f40001003ff80013bb000300449e001826000b00446e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1528 : Good s t1528 := shift hs t1528 35433483264 0x18fe0074e500030028e80057d7000e0028fa00583a001900292900585e001300441d0031a5001a003ffb003202001a003fb300320400150044de003333001a003ff80032ea000100449e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1529 : Good s t1529 := shift hs t1529 35433482240 0x10610074e5000200142c0057e4001c00140e0057d700040018fe0057fa001b0014a800583a00160014f600585e000d0019e400349f00150029be00323f000a0023860031ac000a00297f00319200150024850031a600180024890031db00050024e50031f9000200293c00329000130028e80031f4000900252e00320200180025460032040011002c6a0032a900140028fa00321e0002002929003248000c0028ad00333300060025800032ea000b0028eb0033b6000b003e5e0016ab000700441d0016fc0018003ea3001a5b001b003acc0015e20013003ee5001a890014003ffb00139a0018003fb30013970011003f480017b8000e003b300013d1000b003fbc0017f6000b0044de0017f4001c003ff80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1530 : Good s t1530 := Bundle.recover ready fiveMask_ok wiredM12R6S0 0 (by decide) t1530 q1386 (by decide +kernel) (by decide +kernel)
lemma q1531 : Good s t1531 := shift hs t1531 35433512962 0x14a20074e5000300285e0057d7000e00250700583a001900288800585e0013003a5f0031a5001a003f9f003202001a0044890032040015003f95003333001a003fbb0032ea000100446d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1532 : Good s t1532 := shift hs t1532 35433512993 0x10f40074e5000300251e0057d7000e00255000583a001900250700585e00130036f40031a5001a003f69003202001a003f9f0032040015003f85003333001a003f950032ea0001003fbb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1533 : Good s t1533 := shift hs t1533 35433513024 0x14630074e5000300288f0057d7000e0028d500583a001900255000585e0013003a410031a5001a00445c003202001a003f69003204001500449d003333001a003f850032ea0001003f950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1534 : Good s t1534 := shift hs t1534 35433512992 0xd700074e500080014640057d7000500109b0057fa001c00146300583a00090010f400585e001200282300323f001500200e003192000a0028d6003290000f0025a20031f4001800288f003202000d00251e003204001a00252e0032a900070024cc00321e000500210c00324800020028d500333300160025500032ea000d0025070033b6000d003eaf0016ab0018003a410012d800170036f400130d000f00445c0017b80009003f690013d10013003f9f0017f60013003f590017f4001b003b5d0013bb0013003b27001826001400449d00235e0005003f85001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1535 : Good s t1535 := shift hs t1535 35433512992 0x102800587b00100014640057d7000a00109b0057fa001800146300583a00170010f400585e000a00196c00349f000700282300323f0012001f030031ac001d0024420031a8000300200e00319200120024070031cd0009001f9b0031ba00120024d00031a60018001fae0031a5000d00249a0031db00190020000031f900020028d6003290001e0025a20031f4000f00288f003202001600251e003204001000252e0032a900030024cc00321e000d00210c00324800180028d500333300080025500032ea000d0025070033b6001d003eaf0016ab0006003ee600127c0003003a510012fc0006003a410012d800120036f400130d0017003eea001a5b0009003ab10015e2001b003aa1001a890002003f690013d10002003f9f0017f6000b003f590017f40001003b5d0013bb0003003b27001826000b00449d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1536 : Good s t1536 := shift hs t1536 35433513985 0x107d0074e500030025270057d7000e00210c00583a00190024dd00585e0013003ad10031a5001a003b36003202001a003f410032040015003b5d003333001a003b270032ea0001003f580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1537 : Good s t1537 := shift hs t1537 35433514016 0x109b0074e500030025a20057d7000e0024cc00583a001900210c00585e0013003a4b0031a5001a003f55003202001a003b360032040015003f59003333001a003b5d0032ea0001003b270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1538 : Good s t1538 := shift hs t1538 35433513984 0xd510074e5000800147d0057d7000500140e0057fa001c00109b00583a000900107d00585e00120025ee00323f00150025e1003192000a0028d2003290000f00293c0031f400180025a2003202000d002527003204001a0028e80032a9000700252e00321e000500254600324800020024cc003333001600210c0032ea000d0024dd0033b6000d003e9f0016ab0018003a4b0012d80017003ad100130d000f003f550017b80009003b360013d10013003f410017f60013003f480017f4001b003b300013bb0013003fbc0018260014003f5900235e0005003b5d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1539 : Good s t1539 := shift hs t1539 35433513984 0x100d00587b001000147d0057d7000a00140e0057fa001800109b00583a001700107d00585e000a00152b00349f00070025ee00323f0012001fc90031ac001d0026250031a800030025e1003192001200200e0031cd0009001fea0031ba001200249c0031a600180024850031a5000d001fae0031db001900200c0031f900020028d2003290001e00293c0031f4000f0025a2003202001600252700320400100028e80032a9000300252e00321e000d00254600324800180024cc003333000800210c0032ea000d0024dd0033b6001d003e9f0016ab0006003ab000127c0003003a6c0012fc0006003a4b0012d80012003ad100130d0017003a41001a5b00090036f40015e2001b003a5f001a890002003b360013d10002003f410017f6000b003f480017f40001003b300013bb0003003fbc001826000b003f5900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1540 : Good s t1540 := shift hs t1540 35433515008 0x140e0074e5000300293c0057d7000e00252e00583a001900254600585e0013003ee30031a5001a003fac003202001a003feb0032040015003f48003333001a003b300032ea0001003fbc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1541 : Good s t1541 := shift hs t1541 35433513984 0xd510074e50002000fcd0057e4001c00147d0057d7000400140e0057fa001b00109b00583a001600107d00585e000d00152b00349f00150025ee00323f000a001fc90031ac000a0025e1003192001500249c0031a60018001fae0031db000500200c0031f900020028d2003290001300293c0031f400090025a2003202001800252700320400110028e80032a9001400252e00321e0002002546003248000c0024cc003333000600210c0032ea000b0024dd0033b6000b003e9f0016ab0007003ee30016fc0018003a41001a5b001b0036f40015e20013003a5f001a890014003fac00139a0018003feb0013970011003f550017b8000e003b360013d1000b003f410017f6000b003f480017f4001c003b300013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1542 : Good s t1542 := Bundle.recover ready fiveMask_ok wiredM12R9S0 0 (by decide) t1542 q1386 (by decide +kernel) (by decide +kernel)
lemma q1543 : Good s t1543 := shift hs t1543 35433545729 0x14670074e500030028fc0057d7000e00251e00583a001900285e00585e0013003a6c0031a5001a003f5a003202001a00449f0032040015003f69003333001a003f9f0032ea00010044890033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1544 : Good s t1544 := shift hs t1544 35433545760 0x14640074e500030028d60057d7000e00288f00583a001900251e00585e0013003ab00031a5001a0044a0003202001a003f5a003204001500445c003333001a003f690032ea0001003f9f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1545 : Good s t1545 := shift hs t1545 35433545728 0x10210074e500080018e80057d7000500147d0057fa001c00146400583a000900146700585e001200294d00323f0015002625003192000a002c4c003290000f0028d20031f400180028d6003202000d0028fc003204001a00293c0032a900070025a200321e0005002527003248000200288f003333001600251e0032ea000d00285e0033b6000d0043c50016ab0018003ab00012d80017003a6c00130d000f0044a00017b80009003f5a0013d1001300449f0017f60013003f550017f4001b003b360013bb0013003f41001826001400445c00235e0005003f69001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1546 : Good s t1546 := shift hs t1546 35433545728 0x138000587b00100018e80057d7000a00147d0057fa001800146400583a001700146700585e000a0019d600349f000700294d00323f00120023e70031ac001d0029870031a8000300262500319200120024420031cd00090024490031ba00120028530031a6001800249c0031a5000d0024d00031db00190024b80031f90002002c4c003290001e0028d20031f4000f0028d600320200160028fc003204001000293c0032a900030025a200321e000d002527003248001800288f003333000800251e0032ea000d00285e0033b6001d0043c50016ab0006003f1f00127c0003003f030012fc0006003ab00012d80012003a6c00130d0017003ee6001a5b0009003a510015e2001b003edd001a890002003f5a0013d1000200449f0017f6000b003f550017f40001003b360013bb0003003f41001826000b00445c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1547 : Good s t1547 := shift hs t1547 35433546752 0x147d0074e500030028d20057d7000e0025a200583a001900252700585e0013003f120031a5001a003fee003202001a0040110032040015003f55003333001a003b360032ea0001003f410033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1548 : Good s t1548 := shift hs t1548 35433545728 0x10210074e500020013900057e4001c0018e80057d7000400147d0057fa001b00146400583a001600146700585e000d0019d600349f001500294d00323f000a0023e70031ac000a00262500319200150028530031a600180024d00031db00050024b80031f90002002c4c00329000130028d20031f400090028d600320200180028fc003204001100293c0032a900140025a200321e0002002527003248000c00288f003333000600251e0032ea000b00285e0033b6000b0043c50016ab0007003f120016fc0018003ee6001a5b001b003a510015e20013003edd001a890014003fee00139a001800401100139700110044a00017b8000e003f5a0013d1000b00449f0017f6000b003f550017f4001c003b360013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1549 : Good s t1549 := Bundle.recover ready fiveMask_ok wiredM12R9S0 5 (by decide) t1549 q1424 (by decide +kernel) (by decide +kernel)
lemma q1550 : Good s t1550 := Bundle.recover ready fiveMask_ok wiredM12R18S0 0 (by decide) t1550 q549 (by decide +kernel) (by decide +kernel)
lemma q1551 : Good s t1551 := Bundle.recover ready fiveMask_ok wiredM12R18S0 5 (by decide) t1551 q594 (by decide +kernel) (by decide +kernel)
lemma q1552 : Good s t1552 := shift hs t1552 35436625920 0x18830074e500030027cb0057d7000e00288000583a001900288200585e001300453d0031a5001a003e7c003202001a003efa00320400150043d8003333001a003f300032ea00010043a10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1553 : Good s t1553 := shift hs t1553 1099545182211 0x14470074e500030023180057d7000e00240a00583a001900276b00585e00130037f60031a5001a003881003202001a003bda0032040015003c33003333001a003c670032ea00010040a70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1554 : Good s t1554 := shift hs t1554 1099545182273 0x10da0074e50003001ee70057d7000e00238b00583a001900237b00585e00130035350031a5001a00388a003202001a00389a0032040015003c31003333001a003c6f0032ea0001003c330033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1555 : Good s t1555 := shift hs t1555 1099545182304 0x14770074e500030022ed0057d7000e00275500583a001900238b00585e00130037ee0031a5001a003bd3003202001a00388a0032040015004085003333001a003c310032ea0001003c6f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1556 : Good s t1556 := shift hs t1556 1099545182272 0xe7c0074e500080010770057d7000500104e0057fa001c00147700583a00090010da00585e0012001eae00323f00150023bc003192000a002302003290000f001e180031f400180022ed003202000d001ee7003204001a0023270032a9000700231d00321e0005001f020032480002002755003333001600238b0032ea000d00237b0033b6000d0037d00016ab00180037ee0012d8001700353500130d000f003bd30017b8000900388a0013d1001300389a0017f60013003bab0017f4001b0038a50013bb001300388f001826001400408500235e0005003c31001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1557 : Good s t1557 := shift hs t1557 1099545182272 0x15cd00587b00100010770057d7000a00104e0057fa001800147700583a00170010da00585e000a0023ec00349f0007001eae00323f00120023040031ac001d00237c0031a800030023bc00319200120027c70031cd00090024080031ba0012001e0f0031a60018001dca0031a5000d0022da0031db0019001e710031f90002002302003290001e001e180031f4000f0022ed0032020016001ee700320400100023270032a9000300231d00321e000d001f020032480018002755003333000800238b0032ea000d00237b0033b6001d0037d00016ab000600380a00127c000300354c0012fc00060037ee0012d8001200353500130d0017003b9c001a5b00090038430015e2001b00384b001a89000200388a0013d1000200389a0017f6000b003bab0017f400010038a50013bb000300388f001826000b00408500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1558 : Good s t1558 := shift hs t1558 1099545183234 0x10780074e50003001f600057d7000e001f0400583a001900230800585e00130037ed0031a5001a003590003202001a00385f003204001500388f003333001a00388b0032ea0001003bd80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1559 : Good s t1559 := shift hs t1559 1099545183265 0xda10074e500030019da0057d7000e001f0200583a0019001f0400585e00130035490031a5001a003585003202001a00359000320400150038a5003333001a00388f0032ea000100388b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1560 : Good s t1560 := shift hs t1560 1099545183296 0x104e0074e50003001e180057d7000e00231d00583a0019001f0200585e00130037fb0031a5001a003837003202001a0035850032040015003bab003333001a0038a50032ea000100388f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1561 : Good s t1561 := shift hs t1561 1099545183264 0xc3c0074e50008000d4c0057d700050010670057fa001c00104e00583a0009000da100585e0012001a1900323f001500235d003192000a001e9a003290000f001e7c0031f40018001e18003202000d0019da003204001a00238a0032a9000700232700321e0005001f17003248000200231d0033330016001f020032ea000d001f040033b6000d0034cc0016ab00180037fb0012d8001700354900130d000f0038370017b800090035850013d100130035900017f60013003bfd0017f4001b00387e0013bb00130038a60018260014003bab00235e00050038a5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1562 : Good s t1562 := shift hs t1562 1099545183264 0x11f400587b0010000d4c0057d7000a0010670057fa001800104e00583a0017000da100585e000a001f9500349f0007001a1900323f0012001ead0031ac001d001f180031a8000300235d00319200120023bc0031cd0009001f770031ba00120019330031a60018001de60031a5000d001dca0031db00190019bc0031f90002001e9a003290001e001e7c0031f4000f001e1800320200160019da003204001000238a0032a9000300232700321e000d001f17003248001800231d0033330008001f020032ea000d001f040033b6001d0034cc0016ab00060034f500127c00030032c70012fc00060037fb0012d8001200354900130d00170037ee001a5b00090035350015e2001b00353a001a8900020035850013d100020035900017f6000b003bfd0017f4000100387e0013bb00030038a6001826000b003bab00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1563 : Good s t1563 := shift hs t1563 1099545184257 0x109f0074e50003001f0a0057d7000e001f1700583a001900233b00585e001300383c0031a5001a00358d003202001a003888003204001500387e003333001a0038a60032ea0001003bcf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1564 : Good s t1564 := shift hs t1564 1099545184288 0x10670074e50003001e7c0057d7000e00232700583a0019001f1700585e00130037f70031a5001a00386b003202001a00358d0032040015003bfd003333001a00387e0032ea00010038a60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1565 : Good s t1565 := shift hs t1565 1099545184256 0xdbc0074e500080010300057d700050014030057fa001c00106700583a000900109f00585e0012001a8600323f00150028cd003192000a002334003290000f0023030031f40018001e7c003202000d001f0a003204001a00276a0032a9000700238a00321e000500239600324800020023270033330016001f170032ea000d00233b0033b6000d0037cf0016ab00180037f70012d8001700383c00130d000f00386b0017b8000900358d0013d100130038880017f60013003c000017f4001b0038ba0013bb0013003c1a0018260014003bfd00235e000500387e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1566 : Good s t1566 := shift hs t1566 1099545184256 0x14af00587b00100010300057d7000a0014030057fa001800106700583a001700109f00585e000a001f8c00349f0007001a8600323f001200231e0031ac001d0025ba0031a800030028cd003192001200235d0031cd00090023eb0031ba0012001df30031a600180022bb0031a5000d001de60031db0019001e410031f90002002334003290001e0023030031f4000f001e7c0032020016001f0a003204001000276a0032a9000300238a00321e000d00239600324800180023270033330008001f170032ea000d00233b0033b6001d0037cf0016ab00060034e300127c000300353e0012fc00060037f70012d8001200383c00130d00170037fb001a5b00090035490015e2001b0037ed001a89000200358d0013d100020038880017f6000b003c000017f400010038ba0013bb0003003c1a001826000b003bfd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1567 : Good s t1567 := shift hs t1567 1099545185280 0x14030074e500030023030057d7000e00238a00583a001900239600585e0013003bb10031a5001a0038a1003202001a0038920032040015003c00003333001a0038ba0032ea0001003c1a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1568 : Good s t1568 := shift hs t1568 1099545184256 0xdbc0074e50002000ff60057e4001c0010300057d700040014030057fa001b00106700583a001600109f00585e000d001f8c00349f0015001a8600323f000a00231e0031ac000a0028cd0031920015001df30031a60018001de60031db0005001e410031f9000200233400329000130023030031f40009001e7c0032020018001f0a003204001100276a0032a9001400238a00321e0002002396003248000c0023270033330006001f170032ea000b00233b0033b6000b0037cf0016ab0007003bb10016fc00180037fb001a5b001b0035490015e200130037ed001a8900140038a100139a0018003892001397001100386b0017b8000e00358d0013d1000b0038880017f6000b003c000017f4001c0038ba0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1569 : Good s t1569 := Bundle.recover ready fiveMask_ok wiredM12R15S0 0 (by decide) t1569 q650 (by decide +kernel) (by decide +kernel)
lemma q1570 : Good s t1570 := shift hs t1570 1099545214978 0x10420074e5000300230f0057d7000e001ef100583a001900231800585e00130035120031a5001a003882003202001a003bd4003204001500389a003333001a0038810032ea0001003bda0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1571 : Good s t1571 := shift hs t1571 1099545215009 0xda40074e50003001ebb0057d7000e001ee700583a0019001ef100585e00130032c70031a5001a00388d003202001a003882003204001500388a003333001a00389a0032ea00010038810033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1572 : Good s t1572 := shift hs t1572 1099545215040 0x10770074e500030023020057d7000e0022ed00583a0019001ee700585e00130034f50031a5001a003bdd003202001a00388d0032040015003bd3003333001a00388a0032ea000100389a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1573 : Good s t1573 := shift hs t1573 1099545215008 0xc220074e500080010df0057d70005000d4c0057fa001c00107700583a0009000da400585e00120019d100323f0015001f18003192000a002335003290000f001e9a0031f40018002302003202000d001ebb003204001a001e7c0032a90007001e1800321e00050019da00324800020022ed0033330016001ee70032ea000d001ef10033b6000d0037db0016ab00180034f50012d800170032c700130d000f003bdd0017b8000900388d0013d100130038820017f600130038370017f4001b0035850013bb00130035900018260014003bd300235e000500388a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1574 : Good s t1574 := shift hs t1574 1099545215008 0x117600587b00100010df0057d7000a000d4c0057fa001800107700583a0017000da400585e000a001f4f00349f00070019d100323f0012001eb70031ac001d0023b00031a80003001f18003192001200237c0031cd0009001fd50031ba0012001deb0031a600180019330031a5000d001e0f0031db00190019b90031f90002002335003290001e001e9a0031f4000f0023020032020016001ebb0032040010001e7c0032a90003001e1800321e000d0019da00324800180022ed0033330008001ee70032ea000d001ef10033b6001d0037db0016ab000600380400127c000300354d0012fc00060034f50012d800120032c700130d001700380a001a5b000900354c0015e2001b003540001a89000200388d0013d100020038820017f6000b0038370017f400010035850013bb0003003590001826000b003bd300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1575 : Good s t1575 := shift hs t1575 1099545216001 0xd8c0074e50003001ea20057d7000e0019da00583a0019001f6000585e001300353e0031a5001a0035b7003202001a0038610032040015003585003333001a0035900032ea000100385f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1576 : Good s t1576 := shift hs t1576 1099545216032 0xd4c0074e50003001e9a0057d7000e001e1800583a00190019da00585e00130034e30031a5001a00382d003202001a0035b70032040015003837003333001a0035850032ea00010035900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1577 : Good s t1577 := shift hs t1577 1099545216000 0xc120074e500080010350057d700050010300057fa001c000d4c00583a0009000d8c00585e00120015b500323f00150025ba003192000a002356003290000f0023340031f40018001e9a003202000d001ea2003204001a0023030032a90007001e7c00321e0005001f0a0032480002001e1800333300160019da0032ea000d001f600033b6000d0037df0016ab00180034e30012d8001700353e00130d000f00382d0017b800090035b70013d100130038610017f6001300386b0017f4001b00358d0013bb0013003888001826001400383700235e0005003585001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1578 : Good s t1578 := shift hs t1578 1099545216000 0x113900587b00100010350057d7000a0010300057fa0018000d4c00583a0017000d8c00585e000a001a9d00349f00070015b500323f0012001efb0031ac001d0025860031a800030025ba0031920012001f180031cd0009001fa60031ba0012001e170031a60018001df30031a5000d0019330031db001900199e0031f90002002356003290001e0023340031f4000f001e9a0032020016001ea200320400100023030032a90003001e7c00321e000d001f0a0032480018001e1800333300080019da0032ea000d001f600033b6001d0037df0016ab000600350900127c00030035220012fc00060034e30012d8001200353e00130d00170034f5001a5b00090032c70015e2001b003512001a8900020035b70013d100020038610017f6000b00386b0017f4000100358d0013bb0003003888001826000b00383700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1579 : Good s t1579 := shift hs t1579 1099545217024 0x10300074e500030023340057d7000e001e7c00583a0019001f0a00585e00130038220031a5001a003890003202001a003886003204001500386b003333001a00358d0032ea00010038880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1580 : Good s t1580 := shift hs t1580 1099545216000 0xc120074e50002000d460057e4001c0010350057d700040010300057fa001b000d4c00583a0016000d8c00585e000d001a9d00349f00150015b500323f000a001efb0031ac000a0025ba0031920015001e170031a600180019330031db000500199e0031f9000200235600329000130023340031f40009001e9a0032020018001ea200320400110023030032a90014001e7c00321e0002001f0a003248000c001e1800333300060019da0032ea000b001f600033b6000b0037df0016ab00070038220016fc00180034f5001a5b001b0032c70015e20013003512001a89001400389000139a0018003886001397001100382d0017b8000e0035b70013d1000b0038610017f6000b00386b0017f4001c00358d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1581 : Good s t1581 := Bundle.recover ready fiveMask_ok wiredM12R15S0 5 (by decide) t1581 q661 (by decide +kernel) (by decide +kernel)
lemma q1582 : Good s t1582 := shift hs t1582 1099545247745 0x106c0074e5000300239a0057d7000e001ebb00583a001900230f00585e00130035220031a5001a00389f003202001a003c40003204001500388d003333001a0038820032ea0001003bd40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1583 : Good s t1583 := shift hs t1583 1099545247776 0x10df0074e500030023350057d7000e00230200583a0019001ebb00585e00130035090031a5001a003bdf003202001a00389f0032040015003bdd003333001a00388d0032ea00010038820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1584 : Good s t1584 := shift hs t1584 1099545247744 0xdb90074e500080013dd0057d700050010350057fa001c0010df00583a000900106c00585e0012001a2300323f0015002586003192000a00274a003290000f0023560031f40018002335003202000d00239a003204001a0023340032a90007001e9a00321e0005001ea200324800020023020033330016001ebb0032ea000d00230f0033b6000d003b6a0016ab00180035090012d8001700352200130d000f003bdf0017b8000900389f0013d10013003c400017f6001300382d0017f4001b0035b70013bb00130038610018260014003bdd00235e000500388d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1585 : Good s t1585 := shift hs t1585 1099545247744 0x157400587b00100013dd0057d7000a0010350057fa00180010df00583a001700106c00585e000a001f3300349f0007001a2300323f001200238e0031ac001d0028ff0031a8000300258600319200120023b00031cd00090023970031ba00120023190031a60018001e170031a5000d001deb0031db0019001e2a0031f9000200274a003290001e0023560031f4000f002335003202001600239a00320400100023340032a90003001e9a00321e000d001ea200324800180023020033330008001ebb0032ea000d00230f0033b6001d003b6a0016ab000600384a00127c00030038690012fc00060035090012d8001200352200130d0017003804001a5b000900354d0015e2001b003808001a89000200389f0013d10002003c400017f6000b00382d0017f400010035b70013bb0003003861001826000b003bdd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1586 : Good s t1586 := shift hs t1586 1099545248768 0x10350074e500030023560057d7000e001e9a00583a0019001ea200585e00130037ef0031a5001a0038a4003202001a0038a2003204001500382d003333001a0035b70032ea00010038610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1587 : Good s t1587 := shift hs t1587 1099545247744 0xdb90074e50002000fe40057e4001c0013dd0057d700040010350057fa001b0010df00583a001600106c00585e000d001f3300349f0015001a2300323f000a00238e0031ac000a00258600319200150023190031a60018001deb0031db0005001e2a0031f9000200274a00329000130023560031f40009002335003202001800239a00320400110023340032a90014001e9a00321e0002001ea2003248000c0023020033330006001ebb0032ea000b00230f0033b6000b003b6a0016ab00070037ef0016fc0018003804001a5b001b00354d0015e20013003808001a8900140038a400139a00180038a20013970011003bdf0017b8000e00389f0013d1000b003c400017f6000b00382d0017f4001c0035b70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells27 : List ℕ := [rawCell1728, rawCell1729, rawCell1730, rawCell1731, rawCell1732, rawCell1733, rawCell1734, rawCell1735, rawCell1736, rawCell1737, rawCell1738, rawCell1739, rawCell1740, rawCell1741, rawCell1742, rawCell1743, rawCell1744, rawCell1745, rawCell1746, rawCell1747, rawCell1748, rawCell1749, rawCell1750, rawCell1751, rawCell1752, rawCell1753, rawCell1754, rawCell1755, rawCell1756, rawCell1757, rawCell1758, rawCell1759, rawCell1760, rawCell1761, rawCell1762, rawCell1763, rawCell1764, rawCell1765, rawCell1766, rawCell1767, rawCell1768, rawCell1769, rawCell1770, rawCell1771, rawCell1772, rawCell1773, rawCell1774, rawCell1775, rawCell1776, rawCell1777, rawCell1778, rawCell1779, rawCell1780, rawCell1781, rawCell1782, rawCell1783, rawCell1784, rawCell1785, rawCell1786, rawCell1787, rawCell1788, rawCell1789, rawCell1790, rawCell1791]
def group27 : Short.Bucket s stream stride := ⟨cells27,by decide +kernel,directPush (x:=rawCell1728) (by decide +kernel) q1524 (directPush (x:=rawCell1729) (by decide +kernel) q1525 (directPush (x:=rawCell1730) (by decide +kernel) q1526 (directPush (x:=rawCell1731) (by decide +kernel) q1527 (directPush (x:=rawCell1732) (by decide +kernel) q1528 (directPush (x:=rawCell1733) (by decide +kernel) q1529 (directPush (x:=rawCell1734) (by decide +kernel) q1530 (directPush (x:=rawCell1735) (by decide +kernel) q1531 (directPush (x:=rawCell1736) (by decide +kernel) q1532 (directPush (x:=rawCell1737) (by decide +kernel) q1533 (directPush (x:=rawCell1738) (by decide +kernel) q1534 (directPush (x:=rawCell1739) (by decide +kernel) q1535 (directPush (x:=rawCell1740) (by decide +kernel) q1536 (directPush (x:=rawCell1741) (by decide +kernel) q1537 (directPush (x:=rawCell1742) (by decide +kernel) q1538 (directPush (x:=rawCell1743) (by decide +kernel) q1539 (directPush (x:=rawCell1744) (by decide +kernel) q1540 (directPush (x:=rawCell1745) (by decide +kernel) q1541 (directPush (x:=rawCell1746) (by decide +kernel) q1542 (directPush (x:=rawCell1747) (by decide +kernel) q1543 (directPush (x:=rawCell1748) (by decide +kernel) q1544 (directPush (x:=rawCell1749) (by decide +kernel) q1545 (directPush (x:=rawCell1750) (by decide +kernel) q1546 (directPush (x:=rawCell1751) (by decide +kernel) q1547 (directPush (x:=rawCell1752) (by decide +kernel) q1548 (directPush (x:=rawCell1753) (by decide +kernel) q1549 (directPush (x:=rawCell1754) (by decide +kernel) q1550 (directPush (x:=rawCell1755) (by decide +kernel) q1551 (directPush (x:=rawCell1756) (by decide +kernel) q1552 (directPush (x:=rawCell1757) (by decide +kernel) q1553 (directPush (x:=rawCell1758) (by decide +kernel) q1554 (directPush (x:=rawCell1759) (by decide +kernel) q1555 (directPush (x:=rawCell1760) (by decide +kernel) q1556 (directPush (x:=rawCell1761) (by decide +kernel) q1557 (directPush (x:=rawCell1762) (by decide +kernel) q1558 (directPush (x:=rawCell1763) (by decide +kernel) q1559 (directPush (x:=rawCell1764) (by decide +kernel) q1560 (directPush (x:=rawCell1765) (by decide +kernel) q1561 (directPush (x:=rawCell1766) (by decide +kernel) q1562 (directPush (x:=rawCell1767) (by decide +kernel) q1563 (directPush (x:=rawCell1768) (by decide +kernel) q1564 (directPush (x:=rawCell1769) (by decide +kernel) q1565 (directPush (x:=rawCell1770) (by decide +kernel) q1566 (directPush (x:=rawCell1771) (by decide +kernel) q1567 (directPush (x:=rawCell1772) (by decide +kernel) q1568 (directPush (x:=rawCell1773) (by decide +kernel) q1569 (directPush (x:=rawCell1774) (by decide +kernel) q1570 (directPush (x:=rawCell1775) (by decide +kernel) q1571 (directPush (x:=rawCell1776) (by decide +kernel) q1572 (directPush (x:=rawCell1777) (by decide +kernel) q1573 (directPush (x:=rawCell1778) (by decide +kernel) q1574 (directPush (x:=rawCell1779) (by decide +kernel) q1575 (directPush (x:=rawCell1780) (by decide +kernel) q1576 (directPush (x:=rawCell1781) (by decide +kernel) q1577 (directPush (x:=rawCell1782) (by decide +kernel) q1578 (directPush (x:=rawCell1783) (by decide +kernel) q1579 (directPush (x:=rawCell1784) (by decide +kernel) q1580 (directPush (x:=rawCell1785) (by decide +kernel) q1581 (directPush (x:=rawCell1786) (by decide +kernel) q1582 (directPush (x:=rawCell1787) (by decide +kernel) q1583 (directPush (x:=rawCell1788) (by decide +kernel) q1584 (directPush (x:=rawCell1789) (by decide +kernel) q1585 (directPush (x:=rawCell1790) (by decide +kernel) q1586 (directPush (x:=rawCell1791) (by decide +kernel) q1587 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1588 : Good s t1588 := Bundle.recover ready fiveMask_ok wiredM12R15S0 10 (by decide) t1588 q668 (by decide +kernel) (by decide +kernel)
lemma q1589 : Good s t1589 := Bundle.recover ready fiveMask_ok wiredM12R15S0 15 (by decide) t1589 q669 (by decide +kernel) (by decide +kernel)
lemma q1590 : Good s t1590 := shift hs t1590 1099545280512 0x13dd0074e5000300274a0057d7000e00233500583a001900239a00585e00130037fc0031a5001a003c1b003202001a003c020032040015003bdf003333001a00389f0032ea0001003c400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1591 : Good s t1591 := Bundle.recover ready fiveMask_ok wiredM12R15S0 20 (by decide) t1591 q671 (by decide +kernel) (by decide +kernel)
lemma q1592 : Good s t1592 := Bundle.recover ready fiveMask_ok wiredM12R15S0 25 (by decide) t1592 q672 (by decide +kernel) (by decide +kernel)
lemma q1593 : Good s t1593 := Bundle.recover ready fiveMask_ok wiredM12R15S0 30 (by decide) t1593 q673 (by decide +kernel) (by decide +kernel)
lemma q1594 : Good s t1594 := Bundle.recover ready fiveMask_ok wiredM12R15S0 35 (by decide) t1594 q674 (by decide +kernel) (by decide +kernel)
lemma q1595 : Good s t1595 := Bundle.recover ready fiveMask_ok wiredM12R15S0 40 (by decide) t1595 q687 (by decide +kernel) (by decide +kernel)
lemma q1596 : Good s t1596 := Bundle.recover ready fiveMask_ok wiredM12R15S0 45 (by decide) t1596 q695 (by decide +kernel) (by decide +kernel)
lemma p204 : Good s v204 := Short.verify (d:=stride) hs stream_ok v204 [(0x487712409a67ba1c76fe9c795d4c4620d44e8710baac27c434dd5bb0000000000000000000000000,group5), (0x5400048005bf20a480000146400116d9db0e8b11083bf482e11d6b6a128e776775dea43520,group6), (0x4c00c000704400c00090000000000,group7), (0x187640ede49d1333800000000000000000000000000,group11), (0x74189c692a6b0b20a33374b4dac825a52b472c7aabe4c444026b4030000000000000000000000000,group13), (0x5ab7ed8375d4cac779cec79abce43e41c0f91ec488f877eca81589d685100d2eb63f05644297ec4c,group14), (0x81cd770015a32b4549413851b8eabe0fb5e393ad3c3a9e3b6d3cc80600180700002400003c000000,group15), (0x3000044000780000200e00200001182b633f7d0576e5329995551aae4ce7ceee66108027b9da62e,group16), (0xae080819b63dad6b9180323ac392260188034d79b0acb64c66f4d208800004400002e00000000180,group17), (0x3441018357045a0dcba0358b82b40abcba6aeef2ad23b29c7bb9baf482e3acd3818c6713297ae1e9,group18), (0x95803a0b500000a002cf00011100020122b11400d8013076e000015000e005800a800005848065e0,group19), (0x3ba0102600001bef871eafc98b2c4cf0233d9b2a5cf60ccb002c0a9e44000000,group20), (0x1000c04000c80200180c0019748c003800f03320d801a0400080120900004a94e830c00000000000,group21), (0xc0ddedde4a0dda242d80e0a9ddf044b8806d00006800005c000580004c00f00a002000f001706ba0,group22), (0x46ad61d61c1a6119fa770c51c354f49eb48d498f292cf39eee7b128473c713314af90873d596861,group23), (0x78000000000000000000000000000000000000002400d009c9944a5c41d,group24), (0xce933e4002a927a04848fa0300011000000000000000a8000000000000000000a00000000900000,group25), (0x6ceab897791af0700009b8187b5c0000000000000000000097f5d20a60627de20e80600334e000b0,group26), (0xd17ca1a4ee961d02354292adbd262831ea4c9ebea0aabd06084862b8603c5a539832c634b8d6c4fd,group27)] (Packet.add 24 q1588 (Packet.add 18 q1589 (Packet.add 1 q1590 (Packet.add 9 q1591 (Packet.add 7 q1592 (Packet.add 19 q1593 (Packet.add 17 q1594 (Packet.add 11 q1595 (Packet.add 22 q1596 (partial_zero s)))))))))) (by decide +kernel)
lemma q1597 : Good s t1597 := Bundle.recover ready fiveMask_ok wiredM12R15S0 50 (by decide) t1597 p107 (by decide +kernel) (by decide +kernel)
lemma q1598 : Good s t1598 := Bundle.recover ready fiveMask_ok wiredM12R21S0 0 (by decide) t1598 p82 (by decide +kernel) (by decide +kernel)
lemma q1599 : Good s t1599 := shift hs t1599 35433481249 0x110c0074e5000300210c0057d7000e00252600583a001900250500585e0013003acc0031a5001a003b5d003202001a003b270032040015003fb2003333001a003fa40032ea0001003f860033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1600 : Good s t1600 := shift hs t1600 1099545182242 0x11000074e50003001ef10057d7000e00237b00583a001900240a00585e001300353a0031a5001a00389a003202001a0038810032040015003c6f003333001a003c330032ea0001003c670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p205 : Good s v205 := Short.verify (d:=stride) hs stream_ok v205 [(0x8258c4b98d110210c6d9006d36b1ee58e3e02b1aee0a97a3372dcd40000000000000000000000000,group5), (0x740000c0077ac04f40000157500138eb184e2579ee6e73195c0b28c793e178b491d27b895e,group6), (0xc000c06800f000a0000000000,group7), (0x1a4659725d04f8a6600000000000000000000000000,group11), (0xc1231a5cca71384b98fc8dc7b013cf28466d0cc45d823e201ed4c0b0000000000000000000000000,group13), (0xf2e07b81cd33c416d2e5e29639e6612cb6b8a09a765e03e63b0928ae490f7a0ad84531710d6f4168,group14), (0xcf52709fce82caf3e0c11c42268f2b32ad9dec7151ef1e9aa18e6e0380000680001400003c000000,group15), (0x240001c00003a0903600001d01398f59098f8e1771ecbee253483a06230284d2c8595aad0c,group16), (0x526d7bf160f413ede9d0914182d644e1161a28f7cbb1ab1b6ba4c5c800031c00003000000000360,group17), (0x4841b3017003100ce120f67d64b412648248be8696822c18157893ecd5019dd0b62d5c1c54119c3a,group18), (0xc3012e5010c0010000c000006d80040124d92800d801801000000110008006c00e800006736021e0,group19), (0x1ee0381000000a95e553cbb0c30d152550f55f06064bde2e0ee8f53200000000,group20), (0x6001003000302a0024020005eacc003800b01c406801006c005020068009096a247b200000000000,group21), (0xa9c68a8bb24b50b94d4ef4d335e35cd1c1808000300000240005000064000814000400d000a04200,group22), (0x6e4bd2ca05739eb49516f813e311b1a09b529a51349ab166daf95bd17605cd3699d960b613ac31d,group23), (0x30000000000000000000000000000000000001900c00a024278c3011015,group24), (0x9d24bccc0015c2e2b8b6eaf3d00015000000000000000a0000000000000000000e80000000700000,group25), (0x2e060f1149bf6a000005801ce5e0000000000000000000004475440e9ca4690dda83400720800163,group26), (0x4d236f71349d5cbd12be7a1774d2426a94c6016e1bae68b9b4636d273e699a35cbbef8b82150409e,group27)] (Packet.add 1 q1597 (Packet.add 30 q1598 (Packet.add 20 q1599 (Packet.add 29 q1600 (Packet.add 14 q1588 (Packet.add 23 q1589 (Packet.add 2 q1590 (Packet.add 4 q1591 (Packet.add 15 q1592 (Packet.add 12 q1593 (Packet.add 12 q1594 (Packet.add 23 q1595 (Packet.add 29 q1596 (Packet.add 6 p204 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q1601 : Good s t1601 := Bundle.recover ready fiveMask_ok wiredM12R15S0 55 (by decide) t1601 p106 (by decide +kernel) (by decide +kernel)
lemma q1602 : Good s t1602 := Bundle.recover ready fiveMask_ok wiredM12R21S0 5 (by decide) t1602 p79 (by decide +kernel) (by decide +kernel)
lemma q1603 : Good s t1603 := Bundle.recover ready fiveMask_ok wiredM12R21S0 10 (by decide) t1603 p80 (by decide +kernel) (by decide +kernel)
lemma q1604 : Good s t1604 := Bundle.recover ready fiveMask_ok wiredM12R21S0 15 (by decide) t1604 p81 (by decide +kernel) (by decide +kernel)
lemma p206 : Good s v206 := Short.verify (d:=stride) hs stream_ok v206 [(0x7a0b23760a1579151537b8a2d035d3c056d005467071347c8e54420000000000000000000000000,group5), (0x7800078006762041000001e00800d6a22a70d59f3244515e2a0b921f5aaeec6454deb4b739,group6), (0x2c007801101800900020000000000,group7), (0x2c0a22ed2aeb2681600000000000000000000000000,group11), (0x57a48f37a15b66950a590c4632f3a74794d765ecee2c00bc18158160000000000000000000000000,group13), (0x7452be80972ac37e8f23b1a5a1eed9d0dc8a5b360de29d64516ed5964ee7c01d53ae242b86d3bb67,group14), (0x5150962ac2c5abd50c2718cb07bddd9460d31eca6627bbd11ab6460a801300c0004800003c000000,group15), (0x440001c0000400000e008040000101a3415b00e8f43dd76aff47453831d070078e80fb3c345813a,group16), (0x310540e469eda2d11c76807d814efdd55e5664f2698931f3841ca572800095c000010000000002c0,group17), (0xda8049826704940b23c0c5537c681918a0ef3e6c8d62534e8e122ce58c28bf60a036840e7693e45c,group18), (0xe941484bb978010003bb00007e801800793aec00e000f01f600001100340010003800000caf02aa0,group19), (0x25c0702a00000935fb29210c3657a4a5ec0423330e629ba7b3177c1270000000,group20), (0x5001105800b004000004001c3008001800a01440f000700400e8200a00143d182ab1e00000000000,group21), (0x3172d6491d7dc70406a45527229657a40089000058000040000780004400d81e005400e000b03720,group22), (0x2f712d449805d8a90cd7ac374545758a42579e47bcb49621ced69a28f4400eebdf9f95a6ca78cd9,group23), (0x4000000000000000000000000000000000000801000a029a3b40dcb013,group24), (0xcb0b89cc0062a1d1f4f0557120000900000000000000090000000000000000000880000000b00000,group25), (0x5fd36ab279c0a0000147802703400000000000000000003dc0576045817bc707b02e007716002fc,group26), (0xa4b579cde62e89bb440e4680a8814d16fd704f2f11500dd235670260dcd4b90be81757c40037902e,group27)] (Packet.join (Packet.add 2 q1601 (Packet.add 29 q1602 (Packet.add 18 q1603 (Packet.add 19 q1604 (Packet.add 8 q1598 (Packet.add 13 q1599 (Packet.add 16 q1600 (Packet.add 12 q1588 (Packet.add 9 q1589 (Packet.add 24 q1590 (Packet.add 27 q1591 (Packet.add 26 q1592 (Packet.add 30 q1593 (Packet.add 18 q1594 (Packet.add 27 q1595 (Packet.add 19 q1596 (partial_zero s))))))))))))))))) (Packet.add 23 p204 (Packet.add 27 p205 (partial_zero s)))) (by decide +kernel)
lemma q1605 : Good s t1605 := Bundle.recover ready fiveMask_ok wiredM12R15S1 0 (by decide) t1605 p104 (by decide +kernel) (by decide +kernel)
lemma q1606 : Good s t1606 := Bundle.recover ready fiveMask_ok wiredM12R21S0 20 (by decide) t1606 p78 (by decide +kernel) (by decide +kernel)
lemma p207 : Good s v207 := Short.verify (d:=stride) hs stream_ok v207 [(0xc0a2a34549273274e0692618c2b049b94a0e97624d8b4c489c975fe0000000000000000000000000,group5), (0x1c000300025180ed400003488800b9db2c3862747122c474b0158c45a3e23e859eebd9266e,group6), (0x1c002800207800800080000000000,group7), (0x1ef6d7308ef9d32d600000000000000000000000000,group11), (0x641683af9634dd8acd491a27bc12f03e5ac44fc0a646e45c11c781b0000000000000000000000000,group13), (0x146d78828800140dbfd07358302bd42b8017528f4cc04964c750304e84d185159c50c8045e446d28,group14), (0xeae376daae2d64d72707d46a244bb3e7843316227450713f671a1400000102000058000022000000,group15), (0x50000400003800001e0383000001b45ee9557a71601e9912daaec80895a4d4cf8e2a1465e022dac,group16), (0x44ac951dd505384d639637b14ca58dd50855bb5719867cdf3a8ed1bb800019800002c000000001c0,group17), (0xd2c00b818c027a06054047a4be1008bdb1446fc3366aab396ceb2d5cb80894754e5f679e24e40f57,group18), (0xee814067c668004000820000ff0012009917d4003801b0030000004001400180080000022a100280,group19), (0x19405832000011badebd44e7149eba1c64150a68e971f266440b94e948000000,group20), (0xa800301400502400780c00313dc00078000036e06801900400c82a028015241fc7c8a00000000000,group21), (0x75c65682a1d0b45a9306c8caed7da41c1000000e00000580003c0006c0020140068006801d05820,group22), (0x108cd7618562a13ad907587790ae72f5a0c801e51d64291c83584feceeb57a1000a05e2dd97d489,group23), (0x4c000000000000000000000000000000000000701c0058126571488480b,group24), (0xcea4d96400f70ca59da5aba0c00009000000000000000b8000000000000000000c80000000d00000,group25), (0x17411c11eaa10800000660018d1000000000000000000003da59fc042c8a9a36eb01000090100247,group26), (0xf3ca48732b3a6dd811e31448f1ee1c8298b6d11a9b90101c70852169c31d0a7cd12e1593d4e818a2,group27)] (Packet.join (Packet.add 9 q1605 (Packet.add 22 q1606 (Packet.add 16 q1603 (Packet.add 23 q1604 (Packet.add 20 q1598 (Packet.add 23 q1599 (Packet.add 22 q1600 (Packet.add 28 q1588 (Packet.add 26 q1589 (Packet.add 20 q1590 (Packet.add 13 q1591 (Packet.add 6 q1592 (Packet.add 11 q1593 (Packet.add 15 q1594 (Packet.add 15 q1596 (Packet.add 24 p204 (partial_zero s))))))))))))))))) (Packet.add 24 p205 (partial_zero s))) (by decide +kernel)
lemma q1607 : Good s t1607 := Bundle.recover ready fiveMask_ok wiredM12R15S1 5 (by decide) t1607 p103 (by decide +kernel) (by decide +kernel)
lemma q1608 : Good s t1608 := Bundle.recover ready fiveMask_ok wiredM12R21S0 25 (by decide) t1608 p76 (by decide +kernel) (by decide +kernel)
lemma q1609 : Good s t1609 := Bundle.recover ready fiveMask_ok wiredM12R21S0 30 (by decide) t1609 p77 (by decide +kernel) (by decide +kernel)
lemma q1610 : Good s t1610 := shift hs t1610 100663297 0x1b740074e50003001f980057d7000e00201000583a001900243f00585e0013002dd60031a5001a002e15003202001a002fe60032040015003015003333001a0030130032ea00010031590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1611 : Good s t1611 := shift hs t1611 100663328 0x1ad10074e50003001f8a0057d7000e0023c800583a001900201000585e0013002dee0031a5001a002fee003202001a002e150032040015003153003333001a0030150032ea00010030130033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1612 : Good s t1612 := shift hs t1612 100663296 0x1b990074e50008001a500057d70005001aa20057fa001c001ad100583a0009001b7400585e0012001cbe00323f0015002568003192000a0023f1003290000f001f570031f40018001f8a003202000d001f98003204001a0023cf0032a90007001f9000321e0005001f9300324800020023c800333300160020100032ea000d00243f0033b6000d002f940016ab0018002dee0012d80017002dd600130d000f002fee0017b80009002e150013d10013002fe60017f60013002fef0017f4001b002e0e0013bb0013002ff7001826001400315300235e0005003015001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1613 : Good s t1613 := shift hs t1613 100663296 0x2c7300587b0010001a500057d7000a001aa20057fa0018001ad100583a0017001b7400585e000a001a5800349f0007001cbe00323f00120025ad0031ac001d0026a00031a8000300256800319200120026820031cd00090026b00031ba0012001ef60031a60018001f270031a5000d001f510031db0019001f650031f900020023f1003290001e001f570031f4000f001f8a0032020016001f9800320400100023cf0032a90003001f9000321e000d001f9300324800180023c800333300080020100032ea000d00243f0033b6001d002f940016ab0006002da700127c0003002dc90012fc0006002dee0012d80012002dd600130d0017002fa9001a5b0009002dfb0015e2001b002fd8001a890002002e150013d10002002fe60017f6000b002fef0017f40001002e0e0013bb0003002ff7001826000b00315300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1614 : Good s t1614 := shift hs t1614 100664320 0x1aa20074e50003001f570057d7000e001f9000583a0019001f9300585e0013002f9d0031a5001a002dd7003202001a002e100032040015002fef003333001a002e0e0032ea0001002ff70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1615 : Good s t1615 := shift hs t1615 100663296 0x1b990074e50002001a030057e4001c001a500057d70004001aa20057fa001b001ad100583a0016001b7400585e000d001a5800349f0015001cbe00323f000a0025ad0031ac000a0025680031920015001ef60031a60018001f510031db0005001f650031f900020023f10032900013001f570031f40009001f8a0032020018001f9800320400110023cf0032a90014001f9000321e0002001f93003248000c0023c800333300060020100032ea000b00243f0033b6000b002f940016ab0007002f9d0016fc0018002fa9001a5b001b002dfb0015e20013002fd8001a890014002dd700139a0018002e100013970011002fee0017b8000e002e150013d1000b002fe60017f6000b002fef0017f4001c002e0e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p208 : Good s v208 := Short.verify (d:=stride) hs stream_ok v208 [(0x45f42b2ddc09b8ebbc254a4edd2dcabaf48b94e8dcc4d413dc797270000000000000000000000000,group5), (0xc0000800be30096c00001b77000723a96d1a2130e74a6292edb88d34bc16f952346cc9f67,group6), (0x78001001c00400c80050000000000,group7), (0x1e29e5012547381f800000000000000000000000000,group11), (0xda4ab4c931629189e285ddf15129eb02e7b06c2709ea6abc16e58000000000000000000000000000,group13), (0xb2158a005ca8421c3b70dfb70a554b1ca5cc225ab850bd1aa72a1879dd946f9cc0d7b627289533b7,group14), (0xa1a12bae84a35a19ae17c7938199c28c54eeb197c257b39098bf5a08800c0000001400002a000000,group15), (0x5c000140002000003001814000013dd32c2cee0f00ac7612401e031dd60638de99063d9956dbfd0,group16), (0x8f27744c76400ba93604676184ea204a25695730b3b1251e0966d650800030400001e00000000320,group17), (0x7b40e282640446049c206b8658b0166262c72f1d52ae44db91f3949301e3e9a5413774e8b52e5b6d,group18), (0x79803adaeb580050002e000192000d02357b6c00d000302d6000009001c002400e800004b6805bc0,group19), (0x440c81e000008caf78db1cc85b870238e02e0920137abadb5c0d8a1e6000000,group20), (0xe001603400881a00000a00125cb800e001c00380c0019040000824030004dc64102ae00000000000,group21), (0x75bb42520e51614d65a47b509c87d87a019880008800002400058000540078300028007001b03d40,group22), (0x39c2720917a192f3073186450237b42d594cd0d902603c2fb6e7b3bf5e0deb49b34f8a47281862,group23), (0x10000000000000000000000000000000000001007400880524b92b6ac0c,group24), (0x8147608800c8a82db39d977670000a00000000000000018000000000000000000100000000400000,group25), (0xb9cc862802893200001e282be5a400000000000000000003dd49540c4bd602dd960060006e400219,group26), (0xc2a417a9ed84e56d570299bd23054de18cbf6683275bd6cdc450ab99149179f29213a2cf2591e4dc,group27)] (Packet.join (Packet.add 15 q1607 (Packet.add 16 q1608 (Packet.add 8 q1609 (Packet.add 24 q1606 (Packet.add 28 q1602 (Packet.add 12 q1603 (Packet.add 5 q1598 (Packet.add 23 q1599 (Packet.add 23 q1600 (Packet.add 30 q1588 (Packet.add 27 q1590 (Packet.add 10 q1591 (Packet.add 30 q1592 (Packet.add 3 q1593 (Packet.add 16 q1594 (Packet.add 9 q1595 (partial_zero s))))))))))))))))) (Packet.add 1 q1596 (Packet.add 21 p204 (Packet.add 30 p205 (Packet.add 1 p207 (Packet.add 15 p206 (Packet.add 6 q1610 (Packet.add 16 q1611 (Packet.add 21 q1612 (Packet.add 28 q1613 (Packet.add 8 q1614 (Packet.add 11 q1615 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1616 : Good s t1616 := Bundle.recover ready fiveMask_ok wiredM12R15S1 10 (by decide) t1616 p102 (by decide +kernel) (by decide +kernel)
lemma q1617 : Good s t1617 := Bundle.recover ready fiveMask_ok wiredM12R21S0 35 (by decide) t1617 p75 (by decide +kernel) (by decide +kernel)
lemma p209 : Good s v209 := Short.verify (d:=stride) hs stream_ok v209 [(0x86bb373f680177bdba4e57a0fe0142697035a0a763d7c4976e867860000000000000000000000000,group5), (0x1c0001000c2b20c6400002fca801670aedb274336912af4229f94a2758b86ae884c2302a06,group6), (0x4c006801a00c00f00040000000000,group7), (0x11c20d9861665702e00000000000000000000000000,group11), (0x75f935cc8720558dea4b729cd1c9d10c69935503348e053c1b5740d0000000000000000000000000,group13), (0xdaaf278138768a70ccc59a50a0cab0f796de69d28f54c0221068d80ab996175098de141ade31ed92,group14), (0xdce23cb12eb3cb7dfac416b74ba022d99642846a0162a8b6e935400e80030100004c00002a000000,group15), (0x44000780005000000202832000016ac2e4e098399b5b0f68f4dc0a7c0d33658bf1c9261143a23ce,group16), (0x6554291bbe7482a51f0eb483b4acb8ba80845fa801a1a449298dc3e8000029000000200000000280,group17), (0xcb005c003c054a0d57a030741b841e050f672c0578002b95841f816bf5cf4ce29aa2b84ec9b919f6,group18), (0x9f01ebc6c4f00190033e000192801a003933c400c0014057a00000b0030002c000800001cfa02e80,group19), (0x4080581a0000102dd4734d9cb2c7e69ef4b77058a5168eb2d133b09bc2000000,group20), (0x9801d008009814003815002c65200048000041402000b04400c80a09800ea865ed53000000000000,group21), (0xdbbcd0c66f4b43b931bc74024421517100e380005000006c000040006c00603a0074009000d05b00,group22), (0x3406b30682b5e6c92cc68c7d4842bf082bd0f6d50e6d6ae36a15056cc63e03a8dacc590b8888d42,group23), (0x480000000000000000000000000000000000007034003833b83370e2009,group24), (0xef86140400161ad32dd6e8ed00000b000000000000000f0000000000000000000f00000000500000,group25), (0x8505dae2c34a7400001af0384834000000000000000000016c00e606f69e188d9503a0078350033d,group26), (0xad219a14283ef6b9b0e5cbacaca41440f3b41904e5a0cbaa55814479dc469ea4e575ee232b89e1f3,group27)] (Packet.join (Packet.add 2 q1616 (Packet.add 29 q1617 (Packet.add 9 q1609 (Packet.add 2 q1606 (Packet.add 12 q1602 (Packet.add 18 q1603 (Packet.add 23 q1604 (Packet.add 9 q1599 (Packet.add 12 q1600 (Packet.add 19 q1588 (Packet.add 29 q1589 (Packet.add 3 q1590 (Packet.add 3 q1591 (Packet.add 28 q1592 (Packet.add 3 q1593 (Packet.add 4 q1594 (partial_zero s))))))))))))))))) (Packet.add 27 q1595 (Packet.add 30 q1596 (Packet.add 4 p204 (Packet.add 18 p205 (Packet.add 24 p207 (Packet.add 28 p206 (Packet.add 1 q1610 (Packet.add 23 q1611 (Packet.add 11 q1612 (Packet.add 26 q1613 (Packet.add 8 q1614 (Packet.add 13 q1615 (Packet.add 27 p208 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q1618 : Good s t1618 := Bundle.recover ready fiveMask_ok wiredM12R15S1 15 (by decide) t1618 p101 (by decide +kernel) (by decide +kernel)
lemma q1619 : Good s t1619 := Bundle.recover ready fiveMask_ok wiredM12R21S0 40 (by decide) t1619 p74 (by decide +kernel) (by decide +kernel)
lemma p210 : Good s v210 := Short.verify (d:=stride) hs stream_ok v210 [(0xa5f5556f07f25ef68e35ba1902262debc158588198cf2e3bcf12cc60000000000000000000000000,group5), (0x3c00058009158000c000031d78011b5a3ab11bb6964ad8b407deebf1a3c10f4ba9ba01e50e,group6), (0x4800d800203000c001a0000000000,group7), (0x1bd4d78b44857dc600000000000000000000000000,group11), (0xc4de56bd486cb817c4fddf2b7aa26eba41203f0f01f681741361c050000000000000000000000000,group13), (0xe95bcc8249e5c7e38fba2c96a4888664defde89818f8d0f0bee89a673410d99a4cbde3762084a366,group14), (0xca36ccb540c737a5e6f6a3590bf619a5aabdc6ba26589aeba8aed402800f0780005800003c000000,group15), (0x400030000080000140483400001a15c5d7614240b1544826706de0147073a575ec98ed2ea4773e,group16), (0xc9547692245aa4206733e48de246b32019c807a03f6ecf1a6c5eb030000d60000024000000003a0,group17), (0xb806682ab05f0090a00d530abd011459aa6619c0ae6c818ea0961ac68b9319e836e04328b88d9fe,group18), (0x9d0091142a4801a0035b0000cd801704b8172400500070106000017002c005c00980000391d04a40,group19), (0x2f60c81e00001c0874f24f094610236e405e94b09d986baf7d550376da000000,group20), (0x6001b010001802001c07001e58a400b000c05520c00150400058280e001c02784c62200000000000,group21), (0x588a81d8afbf2f21f970822a9ad26c1e014e80003000004c0002c0003800e8160074005800c01c00,group22), (0x26b56b04b352d000524b7736712deeeb080350ab685aa41ed86c3e5ab95f1325f5a92e0df97d92a,group23), (0x80000000000000000000000000000000000019020000806dc12ecac40f,group24), (0x452d1ca4009ca0e9bde0d504f0000d000000000000000b8000000000000000000e00000000800000,group25), (0xbe95185a62872a000011683706ec000000000000000000002908ce0508041b43d00380059ad001b5,group26), (0x55c87b7656ab22d36acd7f5f1ec1bb56cc573322f71f9f47c42f1b1f3c33196694c3526028305147,group27)] (Packet.join (Packet.add 21 q1618 (Packet.add 10 q1619 (Packet.add 18 q1617 (Packet.add 9 q1608 (Packet.add 12 q1609 (Packet.add 10 q1606 (Packet.add 19 q1602 (Packet.add 18 q1603 (Packet.add 27 q1604 (Packet.add 15 q1598 (Packet.add 26 q1599 (Packet.add 1 q1600 (Packet.add 12 q1588 (Packet.add 27 q1589 (Packet.add 5 q1590 (Packet.add 1 q1591 (partial_zero s))))))))))))))))) (Packet.add 29 q1592 (Packet.add 15 q1594 (Packet.add 29 q1595 (Packet.add 5 q1596 (Packet.add 12 p204 (Packet.add 2 p205 (Packet.add 2 p207 (Packet.add 12 p206 (Packet.add 2 q1610 (Packet.add 23 q1611 (Packet.add 20 q1612 (Packet.add 10 q1613 (Packet.add 16 q1614 (Packet.add 21 q1615 (Packet.add 27 p208 (Packet.add 20 p209 (partial_zero s)))))))))))))))))) (by decide +kernel)
lemma q1620 : Good s t1620 := Bundle.recover ready fiveMask_ok wiredM12R15S1 20 (by decide) t1620 p100 (by decide +kernel) (by decide +kernel)
lemma q1621 : Good s t1621 := Bundle.recover ready fiveMask_ok wiredM12R21S0 45 (by decide) t1621 p73 (by decide +kernel) (by decide +kernel)
lemma q1622 : Good s t1622 := shift hs t1622 100696064 0x1a500074e500030023f10057d7000e001f8a00583a0019001f9800585e0013002da50031a5001a002fe3003202001a002fdf0032040015002fee003333001a002e150032ea0001002fe60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p211 : Good s v211 := Short.verify (d:=stride) hs stream_ok v211 [(0x2c198426b0cb05ef2d325ba5e20eaf4a8a7e26c9e83cb3b205674b0000000000000000000000000,group5), (0x5800044007e12097000001f7500056907d70b3b83a77721bae8cdd0ada8e56ab04470ed98c,group6), (0x74007800804800b001d0000000000,group7), (0x26d8f8f820d63ba4200000000000000000000000000,group11), (0x7929637230aaa326379aea4d11b9ea3ced2b8e1e4d6198c004954130000000000000000000000000,group13), (0xb22cb400a0a3928caeece9dc370ee913eecbe86abb65d610e9f3f21ac872619179bf8730cce948b7,group14), (0xd9c2e3390a5e8ca2c81c8a708a30749f26cca790eecca0c81a40b60000080140003000001a000000,group15), (0x4800020000500000280301c000007e5f5574bafd6882012eb2b65ce11fc05635747b02a08befba4,group16), (0x3b392272121cdc221b2b0517d60fbd22ebb629994b356a4ef3c81cdc000075800003000000000240,group17), (0x1240d7808102da0d29a03b754d6c0abaea9bcfa76d8c200f9d6010c40f60429540b8d65223634ef7,group18), (0xd64041c0422801c003c900003280070125813c00a001a03b2000003000c002c00e800002b5203fc0,group19), (0x41a0b80a00000a6bc3dd005daa4755ccf643b2ab2cf3b39ed8cdf1be02000000,group20), (0xb000e04800a0000054080002ac100058014013002001b0180000340b001496c78ab4a00000000000,group21), (0x2db5e96e689e2353df7dc913226e9dccc18980005000004c000200005c00481e0060005800c00600,group22), (0x249ad990704fbad06aac1dc3ba18bee002dade9189c955104127669e8b8605ac5f08044311d658c,group23), (0x20000000000000000000000000000000000000004c005037a9eb5d2e415,group24), (0x5b580860000c53a9f8932853a0000b00000000000000050000000000000000000b00000000900000,group25), (0x35b1dbf1db32b0000005e826b1cc00000000000000000003aa0b040475e1b58535016004a04003d8,group26), (0x2d2c45e49190929a71121762e90370472e8aa953e6101f738c13bed0f09804329646fc2cc8a0427,group27)] (Packet.join (Packet.add 4 q1620 (Packet.add 27 q1621 (Packet.add 26 q1619 (Packet.add 22 q1617 (Packet.add 19 q1608 (Packet.add 16 q1609 (Packet.add 23 q1606 (Packet.add 4 q1602 (Packet.add 26 q1603 (Packet.add 17 q1604 (Packet.add 3 q1598 (Packet.add 24 q1599 (Packet.add 17 q1600 (Packet.add 29 q1588 (Packet.add 6 q1589 (Packet.add 6 q1590 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 26 q1591 (Packet.add 4 q1592 (Packet.add 4 q1593 (Packet.add 21 q1594 (Packet.add 6 q1595 (Packet.add 4 q1596 (Packet.add 2 p204 (Packet.add 11 p205 (Packet.add 2 p207 (Packet.add 18 p206 (Packet.add 4 q1610 (Packet.add 22 q1611 (Packet.add 29 q1612 (Packet.add 21 q1613 (Packet.add 25 q1614 (Packet.add 5 q1615 (partial_zero s))))))))))))))))) (Packet.add 7 p209 (Packet.add 30 p210 (Packet.add 30 q1622 (partial_zero s)))))) (by decide +kernel)
lemma q1623 : Good s t1623 := Bundle.recover ready fiveMask_ok wiredM12R15S1 25 (by decide) t1623 p99 (by decide +kernel) (by decide +kernel)
lemma q1624 : Good s t1624 := Bundle.recover ready fiveMask_ok wiredM12R21S0 50 (by decide) t1624 p72 (by decide +kernel) (by decide +kernel)
lemma q1625 : Good s t1625 := shift hs t1625 34396438528 0x196b0074e500030028e40057d7000e0028af00583a001900290600585e00130046340031a5001a003fa3003202001a00400900320400150044e5003333001a0040470032ea00010044e20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p212 : Good s v212 := Short.verify (d:=stride) hs stream_ok v212 [(0x9f85d386206ac08bce07a36dbaa9d3ce2ea6a2115872ed959977ce0000000000000000000000000,group5), (0x100002000587006b4000023a5001b1d377162f26b31c0373827087cb26595b0e73d5bba643,group6), (0x4800e801705c00a800b0000000000,group7), (0x1454307991f59c8b800000000000000000000000000,group11), (0x938ba7557690f34aae708e1b64a7c8395e07d69d2767582c0e50c170000000000000000000000000,group13), (0xf5ece6829886cbc2d01c2725cdc06421205b34c7ee7269b8b0cb31eb8e6049a0a3d618f7b188f370,group14), (0x8f7670ef0703847179bb908cb7e946d2fa5112fef5b26f209a10780280030180006c00000a000000,group15), (0x4000140003c0000260400a00001151a0d9eba5ea0dd26160d88a35e4c8bab16f64024669554641,group16), (0xdb7197d17df6b8981bb07cd297bd0985b8fd6a810cde611b4f496502800004c000018000000001a0,group17), (0xa4415102a406c80ab560e347d3a40592f2e9a49eac4582bcf2def879104f6b7dbd5bd9caea4c83a5,group18), (0xb200bdc4874000f0010d00003a001903f805b0007001700220000130016002c0020000067a404520,group19), (0x16007028000001ac6ca60246c710f1d829b304870603b5920e80e2b128000000,group20), (0xd800000800581200541d000aadb800c800902a00c000603000980404801b4dbc3e70c00000000000,group21), (0xde5272b87bab59895dfbf5936a4bb41bc10b000098000078000000007000d036001c008001d07400,group22), (0xcc8c6adc3ea57914fc04cd4b0c247fbd8564349b991d224a83b7bd325db58f4bca9e5ef297382a,group23), (0x60000000000000000000000000000000000001e04400581ef391a32b400,group24), (0x8e7a7d38005f0faa189b2f0c60001700000000000000018000000000000000000d00000001900000,group25), (0x9d6221e90da80400001eb8081780000000000000000000011789c80bc1a304fdc58360066d900038,group26), (0x998e6ade2ead643c938332e57a35821051a2f6662859d00e9be1fd89ee4ae71e91da55b539958a08,group27)] (Packet.join (Packet.add 18 q1623 (Packet.add 13 q1624 (Packet.add 16 q1625 (Packet.add 6 q1621 (Packet.add 1 q1619 (Packet.add 19 q1617 (Packet.add 6 q1608 (Packet.add 29 q1609 (Packet.add 3 q1606 (Packet.add 20 q1602 (Packet.add 30 q1603 (Packet.add 21 q1604 (Packet.add 28 q1598 (Packet.add 9 q1599 (Packet.add 16 q1600 (Packet.add 6 q1589 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 16 q1590 (Packet.add 14 q1591 (Packet.add 3 q1592 (Packet.add 5 q1593 (Packet.add 14 q1594 (Packet.add 17 q1595 (Packet.add 9 q1596 (Packet.add 14 p204 (Packet.add 11 p205 (Packet.add 22 p207 (Packet.add 30 p206 (Packet.add 9 q1610 (Packet.add 1 q1611 (Packet.add 8 q1612 (Packet.add 27 q1613 (Packet.add 30 q1614 (partial_zero s))))))))))))))))) (Packet.add 1 q1615 (Packet.add 21 p208 (Packet.add 20 p209 (Packet.add 23 p210 (Packet.add 6 q1622 (Packet.add 3 p211 (partial_zero s))))))))) (by decide +kernel)
lemma q1626 : Good s t1626 := Quick.move hs ready readyGate12 t1626 p109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1627 : Good s t1627 := Bundle.recover ready fiveMask_ok wiredM12R21S0 55 (by decide) t1627 p52 (by decide +kernel) (by decide +kernel)
lemma q1628 : Good s t1628 := shift hs t1628 1099512676355 0x16480074e500030023fc0057d7000e0024df00583a001900287a00585e0013003ce50031a5001a00395e003202001a003d180032040015003d84003333001a003dab0032ea00010042260033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1629 : Good s t1629 := shift hs t1629 1099512676417 0x11ee0074e50003001fe10057d7000e0024c500583a001900249600585e001300393d0031a5001a003922003202001a0039500032040015003da2003333001a003d950032ea0001003d840033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1630 : Good s t1630 := shift hs t1630 1099512676448 0x15850074e500030024230057d7000e00283d00583a00190024c500585e0013003ca20031a5001a003d10003202001a003922003204001500420b003333001a003da20032ea0001003d950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1631 : Good s t1631 := shift hs t1631 1099512676416 0xf4c0074e5000800112d0057d700050011200057fa001c00158500583a00090011ee00585e001200201600323f0015001dca003192000a00237e003290000f001edd0031f40018002423003202000d001fe1003204001a0023ca0032a9000700240500321e0005002007003248000200283d00333300160024c50032ea000d0024960033b6000d003c990016ab0018003ca20012d8001700393d00130d000f003d100017b800090039220013d100130039500017f60013003d240017f4001b0039590013bb0013003955001826001400420b00235e0005003da2001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1632 : Good s t1632 := shift hs t1632 1099512676416 0x106200587b001000112d0057d7000a0011200057fa001800158500583a00170011ee00585e000a0024e000349f000700201600323f001200225d0031ac001d001e0f0031a80003001dca00319200120022da0031cd0009001e710031ba00120023f40031a600180023f30031a5000d00282c0031db001900247a0031f9000200237e003290001e001edd0031f4000f0024230032020016001fe100320400100023ca0032a9000300240500321e000d002007003248001800283d00333300080024c50032ea000d0024960033b6001d003c990016ab0006003cfd00127c000300396b0012fc0006003ca20012d8001200393d00130d00170041f5001a5b0009003dcc0015e2001b003d50001a8900020039220013d100020039500017f6000b003d240017f400010039590013bb0003003955001826000b00420b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1633 : Good s t1633 := shift hs t1633 1099512677378 0x112e0074e50003001f7a0057d7000e00203900583a001900245200585e0013003cd90031a5001a003606003202001a0039100032040015003955003333001a0039360032ea0001003d1f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1634 : Good s t1634 := shift hs t1634 1099512677409 0xe570074e50003001b2c0057d7000e00200700583a001900203900585e00130039470031a5001a0035f9003202001a0036060032040015003959003333001a0039550032ea00010039360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1635 : Good s t1635 := shift hs t1635 1099512677440 0x11200074e50003001edd0057d7000e00240500583a001900200700585e0013003cc70031a5001a0038eb003202001a0035f90032040015003d24003333001a0039590032ea00010039550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1636 : Good s t1636 := shift hs t1636 1099512677408 0xc7c0074e50008000dae0057d700050010f90057fa001c00112000583a0009000e5700585e0012001aaa00323f0015001de6003192000a00202c003290000f001f660031f40018001edd003202000d001b2c003204001a0024660032a900070023ca00321e000500203a003248000200240500333300160020070032ea000d0020390033b6000d0038e40016ab0018003cc70012d8001700394700130d000f0038eb0017b800090035f90013d100130036060017f60013003ce30017f4001b0039600013bb00130039370018260014003d2400235e0005003959001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1637 : Good s t1637 := shift hs t1637 1099512677408 0xd5700587b0010000dae0057d7000a0010f90057fa001800112000583a0017000e5700585e000a00204800349f0007001aaa00323f0012001de30031ac001d0019330031a80003001de60031920012001dca0031cd00090019bc0031ba0012001f3c0031a600180024020031a5000d0023f30031db0019001ff20031f9000200202c003290001e001f660031f4000f001edd0032020016001b2c00320400100024660032a900030023ca00321e000d00203a003248001800240500333300080020070032ea000d0020390033b6001d0038e40016ab00060038fe00127c00030036000012fc0006003cc70012d8001200394700130d0017003ca2001a5b000900393d0015e2001b00392e001a8900020035f90013d100020036060017f6000b003ce30017f400010039600013bb0003003937001826000b003d2400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1638 : Good s t1638 := shift hs t1638 1099512678401 0x111e0074e50003001fe70057d7000e00203a00583a001900245300585e0013003d120031a5001a003601003202001a0038fb0032040015003960003333001a0039370032ea0001003d050033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1639 : Good s t1639 := shift hs t1639 1099512678432 0x10f90074e50003001f660057d7000e0023ca00583a001900203a00585e0013003cdd0031a5001a0038fd003202001a0036010032040015003ce3003333001a0039600032ea00010039370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1640 : Good s t1640 := shift hs t1640 1099512678400 0xe190074e500080010ae0057d700050015220057fa001c0010f900583a000900111e00585e0012001a9c00323f00150022bb003192000a002429003290000f0023f20031f40018001f66003202000d001fe7003204001a00281c0032a9000700246600321e000500248b00324800020023ca003333001600203a0032ea000d0024530033b6000d003c660016ab0018003cdd0012d80017003d1200130d000f0038fd0017b800090036010013d100130038fb0017f60013003cf60017f4001b00394a0013bb0013003d0f0018260014003ce300235e0005003960001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1641 : Good s t1641 := shift hs t1641 1099512678400 0xff600587b00100010ae0057d7000a0015220057fa00180010f900583a001700111e00585e000a00204400349f0007001a9c00323f00120022930031ac001d001df30031a800030022bb0031920012001de60031cd0009001e410031ba00120023d70031a600180027e10031a5000d0024020031db001900247c0031f90002002429003290001e0023f20031f4000f001f660032020016001fe7003204001000281c0032a9000300246600321e000d00248b00324800180023ca003333000800203a0032ea000d0024530033b6001d003c660016ab00060038f200127c000300390a0012fc0006003cdd0012d80012003d1200130d0017003cc7001a5b00090039470015e2001b003cd9001a8900020036010013d100020038fb0017f6000b003cf60017f4000100394a0013bb0003003d0f001826000b003ce300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1642 : Good s t1642 := shift hs t1642 1099512679424 0x15220074e500030023f20057d7000e00246600583a001900248b00585e001300419f0031a5001a003903003202001a00391c0032040015003cf6003333001a00394a0032ea0001003d0f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells28 : List ℕ := [rawCell1792, rawCell1793, rawCell1794, rawCell1795, rawCell1796, rawCell1797, rawCell1798, rawCell1799, rawCell1800, rawCell1801, rawCell1802, rawCell1803, rawCell1804, rawCell1805, rawCell1806, rawCell1807, rawCell1808, rawCell1809, rawCell1810, rawCell1811, rawCell1812, rawCell1813, rawCell1814, rawCell1815, rawCell1816, rawCell1817, rawCell1818, rawCell1819, rawCell1820, rawCell1821, rawCell1822, rawCell1823, rawCell1824, rawCell1825, rawCell1826, rawCell1827, rawCell1828, rawCell1829, rawCell1830, rawCell1831, rawCell1832, rawCell1833, rawCell1834, rawCell1835, rawCell1836, rawCell1837, rawCell1838, rawCell1839, rawCell1840, rawCell1841, rawCell1842, rawCell1843, rawCell1844, rawCell1845, rawCell1846, rawCell1847, rawCell1848, rawCell1849, rawCell1850, rawCell1851, rawCell1852, rawCell1853, rawCell1854, rawCell1855]
def group28 : Short.Bucket s stream stride := ⟨cells28,by decide +kernel,directPush (x:=rawCell1792) (by decide +kernel) q1588 (directPush (x:=rawCell1793) (by decide +kernel) q1589 (directPush (x:=rawCell1794) (by decide +kernel) q1590 (directPush (x:=rawCell1795) (by decide +kernel) q1591 (directPush (x:=rawCell1796) (by decide +kernel) q1592 (directPush (x:=rawCell1797) (by decide +kernel) q1593 (directPush (x:=rawCell1798) (by decide +kernel) q1594 (directPush (x:=rawCell1799) (by decide +kernel) q1595 (directPush (x:=rawCell1800) (by decide +kernel) q1596 (directPush (x:=rawCell1801) (by decide +kernel) p204 (directPush (x:=rawCell1802) (by decide +kernel) q1597 (directPush (x:=rawCell1803) (by decide +kernel) q1598 (directPush (x:=rawCell1804) (by decide +kernel) q1599 (directPush (x:=rawCell1805) (by decide +kernel) q1600 (directPush (x:=rawCell1806) (by decide +kernel) p205 (directPush (x:=rawCell1807) (by decide +kernel) q1601 (directPush (x:=rawCell1808) (by decide +kernel) q1602 (directPush (x:=rawCell1809) (by decide +kernel) q1603 (directPush (x:=rawCell1810) (by decide +kernel) q1604 (directPush (x:=rawCell1811) (by decide +kernel) p206 (directPush (x:=rawCell1812) (by decide +kernel) q1605 (directPush (x:=rawCell1813) (by decide +kernel) q1606 (directPush (x:=rawCell1814) (by decide +kernel) p207 (directPush (x:=rawCell1815) (by decide +kernel) q1607 (directPush (x:=rawCell1816) (by decide +kernel) q1608 (directPush (x:=rawCell1817) (by decide +kernel) q1609 (directPush (x:=rawCell1818) (by decide +kernel) q1610 (directPush (x:=rawCell1819) (by decide +kernel) q1611 (directPush (x:=rawCell1820) (by decide +kernel) q1612 (directPush (x:=rawCell1821) (by decide +kernel) q1613 (directPush (x:=rawCell1822) (by decide +kernel) q1614 (directPush (x:=rawCell1823) (by decide +kernel) q1615 (directPush (x:=rawCell1824) (by decide +kernel) p208 (directPush (x:=rawCell1825) (by decide +kernel) q1616 (directPush (x:=rawCell1826) (by decide +kernel) q1617 (directPush (x:=rawCell1827) (by decide +kernel) p209 (directPush (x:=rawCell1828) (by decide +kernel) q1618 (directPush (x:=rawCell1829) (by decide +kernel) q1619 (directPush (x:=rawCell1830) (by decide +kernel) p210 (directPush (x:=rawCell1831) (by decide +kernel) q1620 (directPush (x:=rawCell1832) (by decide +kernel) q1621 (directPush (x:=rawCell1833) (by decide +kernel) q1622 (directPush (x:=rawCell1834) (by decide +kernel) p211 (directPush (x:=rawCell1835) (by decide +kernel) q1623 (directPush (x:=rawCell1836) (by decide +kernel) q1624 (directPush (x:=rawCell1837) (by decide +kernel) q1625 (directPush (x:=rawCell1838) (by decide +kernel) p212 (directPush (x:=rawCell1839) (by decide +kernel) q1626 (directPush (x:=rawCell1840) (by decide +kernel) q1627 (directPush (x:=rawCell1841) (by decide +kernel) q1628 (directPush (x:=rawCell1842) (by decide +kernel) q1629 (directPush (x:=rawCell1843) (by decide +kernel) q1630 (directPush (x:=rawCell1844) (by decide +kernel) q1631 (directPush (x:=rawCell1845) (by decide +kernel) q1632 (directPush (x:=rawCell1846) (by decide +kernel) q1633 (directPush (x:=rawCell1847) (by decide +kernel) q1634 (directPush (x:=rawCell1848) (by decide +kernel) q1635 (directPush (x:=rawCell1849) (by decide +kernel) q1636 (directPush (x:=rawCell1850) (by decide +kernel) q1637 (directPush (x:=rawCell1851) (by decide +kernel) q1638 (directPush (x:=rawCell1852) (by decide +kernel) q1639 (directPush (x:=rawCell1853) (by decide +kernel) q1640 (directPush (x:=rawCell1854) (by decide +kernel) q1641 (directPush (x:=rawCell1855) (by decide +kernel) q1642 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1643 : Good s t1643 := shift hs t1643 1099512678400 0xe190074e500020015140057e4001c0010ae0057d700040015220057fa001b0010f900583a001600111e00585e000d00204400349f0015001a9c00323f000a0022930031ac000a0022bb00319200150023d70031a600180024020031db000500247c0031f9000200242900329000130023f20031f40009001f660032020018001fe7003204001100281c0032a9001400246600321e000200248b003248000c0023ca003333000600203a0032ea000b0024530033b6000b003c660016ab000700419f0016fc0018003cc7001a5b001b0039470015e20013003cd9001a89001400390300139a001800391c00139700110038fd0017b8000e0036010013d1000b0038fb0017f6000b003cf60017f4001c00394a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1644 : Good s t1644 := Bundle.recover ready fiveMask_ok wiredM12R6S0 5 (by decide) t1644 q686 (by decide +kernel) (by decide +kernel)
lemma q1645 : Good s t1645 := shift hs t1645 1099512709122 0x11040074e500030024240057d7000e00206200583a00190023fc00585e00130038f00031a5001a003941003202001a003ce60032040015003950003333001a00395e0032ea0001003d180033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1646 : Good s t1646 := shift hs t1646 1099512709153 0xe0c0074e50003001fd30057d7000e001fe100583a001900206200585e00130036000031a5001a003929003202001a0039410032040015003922003333001a0039500032ea000100395e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1647 : Good s t1647 := shift hs t1647 1099512709184 0x112d0074e5000300237e0057d7000e00242300583a0019001fe100585e00130038fe0031a5001a003ceb003202001a0039290032040015003d10003333001a0039220032ea00010039500033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1648 : Good s t1648 := shift hs t1648 1099512709152 0xc680074e500080011050057d70005000dae0057fa001c00112d00583a0009000e0c00585e0012001a8e00323f0015001933003192000a002457003290000f00202c0031f4001800237e003202000d001fd3003204001a001f660032a90007001edd00321e0005001b2c00324800020024230033330016001fe10032ea000d0020620033b6000d003c880016ab00180038fe0012d8001700360000130d000f003ceb0017b800090039290013d100130039410017f600130038eb0017f4001b0035f90013bb00130036060018260014003d1000235e0005003922001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1649 : Good s t1649 := shift hs t1649 1099512709152 0xd3300587b00100011050057d7000a000dae0057fa001800112d00583a0017000e0c00585e000a00201c00349f0007001a8e00323f0012001db20031ac001d001deb0031a800030019330031920012001e0f0031cd00090019b90031ba00120024060031a60018001f3c0031a5000d0023f40031db0019001f940031f90002002457003290001e00202c0031f4000f00237e0032020016001fd30032040010001f660032a90003001edd00321e000d001b2c00324800180024230033330008001fe10032ea000d0020620033b6001d003c880016ab0006003cb400127c00030039510012fc00060038fe0012d8001200360000130d0017003cfd001a5b000900396b0015e2001b00391e001a8900020039290013d100020039410017f6000b0038eb0017f400010035f90013bb0003003606001826000b003d1000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1650 : Good s t1650 := shift hs t1650 1099512710145 0xdca0074e500030020570057d7000e001b2c00583a0019001f7a00585e001300390a0031a5001a003607003202001a0038ff00320400150035f9003333001a0036060032ea00010039100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1651 : Good s t1651 := shift hs t1651 1099512710176 0xdae0074e5000300202c0057d7000e001edd00583a0019001b2c00585e00130038f20031a5001a0038e8003202001a00360700320400150038eb003333001a0035f90032ea00010036060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1652 : Good s t1652 := shift hs t1652 1099512710144 0xc4d0074e5000800109e0057d700050010ae0057fa001c000dae00583a0009000dca00585e00120016ac00323f0015001df3003192000a002400003290000f0024290031f4001800202c003202000d002057003204001a0023f20032a90007001f6600321e0005001fe70032480002001edd0033330016001b2c0032ea000d001f7a0033b6000d003c9d0016ab00180038f20012d8001700390a00130d000f0038e80017b800090036070013d100130038ff0017f600130038fd0017f4001b0036010013bb00130038fb00182600140038eb00235e00050035f9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1653 : Good s t1653 := shift hs t1653 1099512710144 0xd4600587b001000109e0057d7000a0010ae0057fa0018000dae00583a0017000dca00585e000a001b2a00349f00070016ac00323f0012001d8f0031ac001d001e170031a80003001df300319200120019330031cd000900199e0031ba001200242a0031a600180023d70031a5000d001f3c0031db0019001f760031f90002002400003290001e0024290031f4000f00202c003202001600205700320400100023f20032a90003001f6600321e000d001fe70032480018001edd0033330008001b2c0032ea000d001f7a0033b6001d003c9d0016ab00060038ee00127c000300391a0012fc00060038f20012d8001200390a00130d00170038fe001a5b00090036000015e2001b0038f0001a8900020036070013d100020038ff0017f6000b0038fd0017f400010036010013bb00030038fb001826000b0038eb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1654 : Good s t1654 := shift hs t1654 1099512711168 0x10ae0074e500030024290057d7000e001f6600583a0019001fe700585e0013003cbe0031a5001a0038d3003202001a00395600320400150038fd003333001a0036010032ea00010038fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1655 : Good s t1655 := shift hs t1655 1099512710144 0xc4d0074e500020010e60057e4001c00109e0057d700040010ae0057fa001b000dae00583a0016000dca00585e000d001b2a00349f00150016ac00323f000a001d8f0031ac000a001df3003192001500242a0031a60018001f3c0031db0005001f760031f9000200240000329000130024290031f4000900202c003202001800205700320400110023f20032a90014001f6600321e0002001fe7003248000c001edd0033330006001b2c0032ea000b001f7a0033b6000b003c9d0016ab0007003cbe0016fc00180038fe001a5b001b0036000015e200130038f0001a8900140038d300139a001800395600139700110038e80017b8000e0036070013d1000b0038ff0017f6000b0038fd0017f4001c0036010013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1656 : Good s t1656 := Bundle.recover ready fiveMask_ok wiredM12R9S0 10 (by decide) t1656 q686 (by decide +kernel) (by decide +kernel)
lemma q1657 : Good s t1657 := shift hs t1657 1099512741889 0x11140074e500030024c20057d7000e001fd300583a001900242400585e001300391a0031a5001a00394b003202001a003cdf0032040015003929003333001a0039410032ea0001003ce60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1658 : Good s t1658 := shift hs t1658 1099512741920 0x11050074e500030024570057d7000e00237e00583a0019001fd300585e00130038ee0031a5001a003ccd003202001a00394b0032040015003ceb003333001a0039290032ea00010039410033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1659 : Good s t1659 := shift hs t1659 1099512741888 0xe410074e500080014b20057d7000500109e0057fa001c00110500583a000900111400585e0012001af300323f0015001e17003192000a002802003290000f0024000031f40018002457003202000d0024c2003204001a0024290032a9000700202c00321e0005002057003248000200237e0033330016001fd30032ea000d0024240033b6000d0041680016ab00180038ee0012d8001700391a00130d000f003ccd0017b8000900394b0013d10013003cdf0017f600130038e80017f4001b0036070013bb00130038ff0018260014003ceb00235e0005003929001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1660 : Good s t1660 := shift hs t1660 1099512741888 0xfe400587b00100014b20057d7000a00109e0057fa001800110500583a001700111400585e000a00204100349f0007001af300323f00120022990031ac001d0023190031a80003001e170031920012001deb0031cd0009001e2a0031ba00120027bc0031a6001800242a0031a5000d0024060031db001900246d0031f90002002802003290001e0024000031f4000f00245700320200160024c200320400100024290032a9000300202c00321e000d002057003248001800237e0033330008001fd30032ea000d0024240033b6001d0041680016ab0006003d2100127c0003003cf20012fc00060038ee0012d8001200391a00130d0017003cb4001a5b00090039510015e2001b003d06001a89000200394b0013d10002003cdf0017f6000b0038e80017f400010036070013bb00030038ff001826000b003ceb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1661 : Good s t1661 := shift hs t1661 1099512742912 0x109e0074e500030024000057d7000e00202c00583a001900205700585e0013003c940031a5001a003904003202001a00393200320400150038e8003333001a0036070032ea00010038ff0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1662 : Good s t1662 := shift hs t1662 1099512741888 0xe410074e5000200146f0057e4001c0014b20057d7000400109e0057fa001b00110500583a001600111400585e000d00204100349f0015001af300323f000a0022990031ac000a001e1700319200150027bc0031a600180024060031db000500246d0031f9000200280200329000130024000031f4000900245700320200180024c200320400110024290032a9001400202c00321e0002002057003248000c00237e0033330006001fd30032ea000b0024240033b6000b0041680016ab0007003c940016fc0018003cb4001a5b001b0039510015e20013003d06001a89001400390400139a00180039320013970011003ccd0017b8000e00394b0013d1000b003cdf0017f6000b0038e80017f4001c0036070013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1663 : Good s t1663 := Bundle.recover ready fiveMask_ok wiredM12R9S0 15 (by decide) t1663 q694 (by decide +kernel) (by decide +kernel)
lemma q1664 : Good s t1664 := Bundle.recover ready fiveMask_ok wiredM12R6S0 10 (by decide) t1664 q699 (by decide +kernel) (by decide +kernel)
lemma q1665 : Good s t1665 := shift hs t1665 1099512774656 0x14b20074e500030028020057d7000e00245700583a00190024c200585e0013003c810031a5001a003d02003202001a003d290032040015003ccd003333001a00394b0032ea0001003cdf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1666 : Good s t1666 := Bundle.recover ready fiveMask_ok wiredM12R9S0 20 (by decide) t1666 q697 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
