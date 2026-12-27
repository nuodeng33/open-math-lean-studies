import SevenConeTopoCore
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem sevenCubeTopo_from_chunks
    (h:∀ k:Fin 33,graphTopoRange sevenCubeOps (k.val*64) 64=true):
    GraphTopological sevenCubeOps:=by
  have hs:sevenCubeOps.size=2107:=by decide +kernel
  intro i
  have hi:i.val<2107:=by simpa only [hs] using i.isLt
  have hb:i.val/64<33:=by omega
  let k:Fin 33:=⟨i.val/64,hb⟩
  have he:k.val*64+i.val%64=i.val:=by dsimp [k];omega
  have hq:=graphTopoRange_at (h k) (i.val%64) (Nat.mod_lt _ (by decide))
  rw [he] at hq
  exact graphTopoAt_sound hq i.isLt
#print axioms sevenCubeTopo_from_chunks
end ChapterSixVolume
