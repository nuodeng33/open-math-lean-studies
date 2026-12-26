module

public import TensorFrontiers.TR10.Cubic.Instance.Atlas

/-! Kernel check of the vertex tables. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Verify
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open Normalize.Sparse

private theorem dual_vertex_0_178 : block (vertexOk dualD face) 0 178 = true := by decide +kernel
private theorem dual_vertex_178_179 : block (vertexOk dualD face) 178 179 = true := by decide +kernel
private theorem dual_vertex_0_357 : block (vertexOk dualD face) 0 357 = true :=
  block_join (lo := 0) (a := 178) (b := 179) dual_vertex_0_178 dual_vertex_178_179
private theorem dual_vertex_357_178 : block (vertexOk dualD face) 357 178 = true := by decide +kernel
private theorem dual_vertex_535_179 : block (vertexOk dualD face) 535 179 = true := by decide +kernel
private theorem dual_vertex_357_357 : block (vertexOk dualD face) 357 357 = true :=
  block_join (lo := 357) (a := 178) (b := 179) dual_vertex_357_178 dual_vertex_535_179
private theorem dual_vertex_0_714 : block (vertexOk dualD face) 0 714 = true :=
  block_join (lo := 0) (a := 357) (b := 357) dual_vertex_0_357 dual_vertex_357_357
private theorem dual_vertex_714_178 : block (vertexOk dualD face) 714 178 = true := by decide +kernel
private theorem dual_vertex_892_179 : block (vertexOk dualD face) 892 179 = true := by decide +kernel
private theorem dual_vertex_714_357 : block (vertexOk dualD face) 714 357 = true :=
  block_join (lo := 714) (a := 178) (b := 179) dual_vertex_714_178 dual_vertex_892_179
private theorem dual_vertex_1071_178 : block (vertexOk dualD face) 1071 178 = true := by decide +kernel
private theorem dual_vertex_1249_179 : block (vertexOk dualD face) 1249 179 = true := by decide +kernel
private theorem dual_vertex_1071_357 : block (vertexOk dualD face) 1071 357 = true :=
  block_join (lo := 1071) (a := 178) (b := 179) dual_vertex_1071_178 dual_vertex_1249_179
private theorem dual_vertex_714_714 : block (vertexOk dualD face) 714 714 = true :=
  block_join (lo := 714) (a := 357) (b := 357) dual_vertex_714_357 dual_vertex_1071_357
private theorem dual_vertex_0_1428 : block (vertexOk dualD face) 0 1428 = true :=
  block_join (lo := 0) (a := 714) (b := 714) dual_vertex_0_714 dual_vertex_714_714

theorem dual_vertex : ∀ u, (vertexOk dualD face) u = true := all_checked dual_vertex_0_1428

end TensorFrontiers.TR10.Cubic.Instance
