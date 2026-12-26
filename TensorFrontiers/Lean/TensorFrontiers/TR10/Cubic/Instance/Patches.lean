module

public import TensorFrontiers.TR10.Cubic.Instance.Adjacency
public import TensorFrontiers.TR10.Cubic.Graph

/-! Closed stars in the protected zone. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000


def protectedStar (i : Fin 132) : Bool :=
  Graph.patchCheck face inc adj (i.castLE (by decide))


private theorem around_0_4 : block (protectedStar) 0 4 = true := by decide +kernel
private theorem around_4_4 : block (protectedStar) 4 4 = true := by decide +kernel
private theorem around_0_8 : block (protectedStar) 0 8 = true :=
  block_join (lo := 0) (a := 4) (b := 4) around_0_4 around_4_4
private theorem around_8_4 : block (protectedStar) 8 4 = true := by decide +kernel
private theorem around_12_4 : block (protectedStar) 12 4 = true := by decide +kernel
private theorem around_8_8 : block (protectedStar) 8 8 = true :=
  block_join (lo := 8) (a := 4) (b := 4) around_8_4 around_12_4
private theorem around_0_16 : block (protectedStar) 0 16 = true :=
  block_join (lo := 0) (a := 8) (b := 8) around_0_8 around_8_8
private theorem around_16_4 : block (protectedStar) 16 4 = true := by decide +kernel
private theorem around_20_4 : block (protectedStar) 20 4 = true := by decide +kernel
private theorem around_16_8 : block (protectedStar) 16 8 = true :=
  block_join (lo := 16) (a := 4) (b := 4) around_16_4 around_20_4
private theorem around_24_4 : block (protectedStar) 24 4 = true := by decide +kernel
private theorem around_28_5 : block (protectedStar) 28 5 = true := by decide +kernel
private theorem around_24_9 : block (protectedStar) 24 9 = true :=
  block_join (lo := 24) (a := 4) (b := 5) around_24_4 around_28_5
private theorem around_16_17 : block (protectedStar) 16 17 = true :=
  block_join (lo := 16) (a := 8) (b := 9) around_16_8 around_24_9
private theorem around_0_33 : block (protectedStar) 0 33 = true :=
  block_join (lo := 0) (a := 16) (b := 17) around_0_16 around_16_17
private theorem around_33_4 : block (protectedStar) 33 4 = true := by decide +kernel
private theorem around_37_4 : block (protectedStar) 37 4 = true := by decide +kernel
private theorem around_33_8 : block (protectedStar) 33 8 = true :=
  block_join (lo := 33) (a := 4) (b := 4) around_33_4 around_37_4
private theorem around_41_4 : block (protectedStar) 41 4 = true := by decide +kernel
private theorem around_45_4 : block (protectedStar) 45 4 = true := by decide +kernel
private theorem around_41_8 : block (protectedStar) 41 8 = true :=
  block_join (lo := 41) (a := 4) (b := 4) around_41_4 around_45_4
private theorem around_33_16 : block (protectedStar) 33 16 = true :=
  block_join (lo := 33) (a := 8) (b := 8) around_33_8 around_41_8
private theorem around_49_4 : block (protectedStar) 49 4 = true := by decide +kernel
private theorem around_53_4 : block (protectedStar) 53 4 = true := by decide +kernel
private theorem around_49_8 : block (protectedStar) 49 8 = true :=
  block_join (lo := 49) (a := 4) (b := 4) around_49_4 around_53_4
private theorem around_57_4 : block (protectedStar) 57 4 = true := by decide +kernel
private theorem around_61_5 : block (protectedStar) 61 5 = true := by decide +kernel
private theorem around_57_9 : block (protectedStar) 57 9 = true :=
  block_join (lo := 57) (a := 4) (b := 5) around_57_4 around_61_5
private theorem around_49_17 : block (protectedStar) 49 17 = true :=
  block_join (lo := 49) (a := 8) (b := 9) around_49_8 around_57_9
private theorem around_33_33 : block (protectedStar) 33 33 = true :=
  block_join (lo := 33) (a := 16) (b := 17) around_33_16 around_49_17
private theorem around_0_66 : block (protectedStar) 0 66 = true :=
  block_join (lo := 0) (a := 33) (b := 33) around_0_33 around_33_33
private theorem around_66_4 : block (protectedStar) 66 4 = true := by decide +kernel
private theorem around_70_4 : block (protectedStar) 70 4 = true := by decide +kernel
private theorem around_66_8 : block (protectedStar) 66 8 = true :=
  block_join (lo := 66) (a := 4) (b := 4) around_66_4 around_70_4
private theorem around_74_4 : block (protectedStar) 74 4 = true := by decide +kernel
private theorem around_78_4 : block (protectedStar) 78 4 = true := by decide +kernel
private theorem around_74_8 : block (protectedStar) 74 8 = true :=
  block_join (lo := 74) (a := 4) (b := 4) around_74_4 around_78_4
private theorem around_66_16 : block (protectedStar) 66 16 = true :=
  block_join (lo := 66) (a := 8) (b := 8) around_66_8 around_74_8
private theorem around_82_4 : block (protectedStar) 82 4 = true := by decide +kernel
private theorem around_86_4 : block (protectedStar) 86 4 = true := by decide +kernel
private theorem around_82_8 : block (protectedStar) 82 8 = true :=
  block_join (lo := 82) (a := 4) (b := 4) around_82_4 around_86_4
private theorem around_90_4 : block (protectedStar) 90 4 = true := by decide +kernel
private theorem around_94_5 : block (protectedStar) 94 5 = true := by decide +kernel
private theorem around_90_9 : block (protectedStar) 90 9 = true :=
  block_join (lo := 90) (a := 4) (b := 5) around_90_4 around_94_5
private theorem around_82_17 : block (protectedStar) 82 17 = true :=
  block_join (lo := 82) (a := 8) (b := 9) around_82_8 around_90_9
private theorem around_66_33 : block (protectedStar) 66 33 = true :=
  block_join (lo := 66) (a := 16) (b := 17) around_66_16 around_82_17
private theorem around_99_4 : block (protectedStar) 99 4 = true := by decide +kernel
private theorem around_103_4 : block (protectedStar) 103 4 = true := by decide +kernel
private theorem around_99_8 : block (protectedStar) 99 8 = true :=
  block_join (lo := 99) (a := 4) (b := 4) around_99_4 around_103_4
private theorem around_107_4 : block (protectedStar) 107 4 = true := by decide +kernel
private theorem around_111_4 : block (protectedStar) 111 4 = true := by decide +kernel
private theorem around_107_8 : block (protectedStar) 107 8 = true :=
  block_join (lo := 107) (a := 4) (b := 4) around_107_4 around_111_4
private theorem around_99_16 : block (protectedStar) 99 16 = true :=
  block_join (lo := 99) (a := 8) (b := 8) around_99_8 around_107_8
private theorem around_115_4 : block (protectedStar) 115 4 = true := by decide +kernel
private theorem around_119_4 : block (protectedStar) 119 4 = true := by decide +kernel
private theorem around_115_8 : block (protectedStar) 115 8 = true :=
  block_join (lo := 115) (a := 4) (b := 4) around_115_4 around_119_4
private theorem around_123_4 : block (protectedStar) 123 4 = true := by decide +kernel
private theorem around_127_5 : block (protectedStar) 127 5 = true := by decide +kernel
private theorem around_123_9 : block (protectedStar) 123 9 = true :=
  block_join (lo := 123) (a := 4) (b := 5) around_123_4 around_127_5
private theorem around_115_17 : block (protectedStar) 115 17 = true :=
  block_join (lo := 115) (a := 8) (b := 9) around_115_8 around_123_9
private theorem around_99_33 : block (protectedStar) 99 33 = true :=
  block_join (lo := 99) (a := 16) (b := 17) around_99_16 around_115_17
private theorem around_66_66 : block (protectedStar) 66 66 = true :=
  block_join (lo := 66) (a := 33) (b := 33) around_66_33 around_99_33
private theorem around_0_132 : block (protectedStar) 0 132 = true :=
  block_join (lo := 0) (a := 66) (b := 66) around_0_66 around_66_66

theorem around : ∀ u, (protectedStar) u = true := all_checked around_0_132

theorem patches (i : Fin 1428) (hi : i.val < 132) :
    Graph.patchCheck face inc adj i = true :=
  around ⟨i.val,hi⟩

end TensorFrontiers.TR10.Cubic.Instance
