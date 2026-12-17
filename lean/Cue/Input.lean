import Cue.PackedRead

/-!
# Explicit integer coefficients for the differential operators and fields

All closed arithmetic below the main theorem takes place on literal data.
The reifier elaborates the inputs once from the original source files.
The checks at the end compare every exponent and signed coefficient.
-/
namespace Cue
open Packed
namespace ExactData

set_option maxRecDepth 8000
set_option compiler.extract_closed false
set_option maxHeartbeats 0

def pu : List (List Cell) := by run_tac Reify.table Input.readU
def qs : List (List Cell) := by run_tac Reify.table Input.readS
def dn : List (List Cell) := by run_tac Reify.table (Input.readShift Input.dnShift)
def main : Fields := by run_tac Reify.field Input.mainData
def down : Fields := by run_tac Reify.field Input.downData

end ExactData

namespace Input

def polys (rows : List (List Cell)) := rows.map fun row => (Witness.params row).p
def P := polys ExactData.pu
def Q := polys ExactData.qs
def dn := polys ExactData.dn
def mainF := ExactData.main.initial
def downF := ExactData.down.initial

def up := value (readShift upShift)
def upF := value upData
def flatF := value flatData

def matchesFiles : Bool :=
  sameTable P readU && sameTable Q readS && sameTable dn (readShift dnShift) &&
  sameFields mainF mainData && sameFields downF downData

run_cmd do
  unless matchesFiles do throwError "input reconstruction failed"

end Input
end Cue
