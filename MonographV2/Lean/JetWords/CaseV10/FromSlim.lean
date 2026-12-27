import JetWords.Slim.Passage
import JetWords.Slim.V10.Data

namespace JetWords.CaseV10
def m : Layout := Slim.V10.m
def d : Test := Slim.V10.d.lift
def xs : Array Input := Slim.V10.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V10.m Slim.V10.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V10.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV10
