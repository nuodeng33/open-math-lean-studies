import JetWords.Slim.Passage
import JetWords.Slim.V08.Data

namespace JetWords.CaseV08
def m : Layout := Slim.V08.m
def d : Test := Slim.V08.d.lift
def xs : Array Input := Slim.V08.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V08.m Slim.V08.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V08.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV08
