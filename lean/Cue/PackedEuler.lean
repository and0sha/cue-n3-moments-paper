import Cue.PackedModel

/-!
Small normal forms for six Euler numerators. The sparse expressions
are only hints. At each step the kernel checks them against the
recurrence with the previously checked numerator. Its projection to
the original sparse polynomial is definitionally unchanged.
-/
namespace Cue.Packed.Model
open Witness
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def step (i : ℕ) (prev : Witness) :=
  (u*(1*B*diff 5 prev + (k - 1*cn i)*diff 5 B*prev)).reduce

def replaceForm (r : Radix) (x y : Witness) (h : verify r x y = true) : Witness :=
  ⟨x.p,y.f,y.eq.trans (sound r x y h).symm⟩

def stepRadix : Radix := ⟨40,7,7,13⟩
def q0 : Witness := 1

def table1 : Witness :=
  column 0 1 0 0 [(1,2,2)] +
  column 0 0 1 0 [(1,1,-2)]

theorem eq1 : verify stepRadix (step 0 q0) table1 = true := by decide +kernel
def q1 := replaceForm stepRadix (step 0 q0) table1 eq1

def table2 : Witness :=
  column 0 2 0 0 [(2,4,4)] +
  column 0 1 1 0 [(2,3,-8),(1,3,-2)] +
  column 0 1 0 1 [(1,2,12)] +
  column 0 0 2 0 [(2,2,4)] +
  column 0 0 1 1 [(1,1,-6)]

theorem eq2 : verify stepRadix (step 1 q1) table2 = true := by decide +kernel
def q2 := replaceForm stepRadix (step 1 q1) table2 eq2

def table3 : Witness :=
  column 0 3 0 0 [(3,6,8)] +
  column 0 2 1 0 [(3,5,-24),(2,5,-12),(1,5,2)] +
  column 0 2 0 1 [(2,4,72),(1,4,-24)] +
  column 0 1 2 0 [(3,4,24),(2,4,12),(1,4,4)] +
  column 0 1 1 1 [(2,3,-108)] +
  column 0 1 0 2 [(1,2,72)] +
  column 0 0 3 0 [(3,3,-8)] +
  column 0 0 2 1 [(2,2,36),(1,2,-12)] +
  column 0 0 1 2 [(1,1,-18)]

theorem eq3 : verify stepRadix (step 2 q2) table3 = true := by decide +kernel
def q3 := replaceForm stepRadix (step 2 q2) table3 eq3

def table4 : Witness :=
  column 0 4 0 0 [(4,8,16)] +
  column 0 3 1 0 [(4,7,-64),(3,7,-48),(2,7,16),(1,7,-2)] +
  column 0 3 0 1 [(3,6,288),(2,6,-192),(1,6,48)] +
  column 0 2 2 0 [(4,6,96),(3,6,96),(2,6,28),(1,6,-16)] +
  column 0 2 1 1 [(3,5,-720),(2,5,48),(1,5,78)] +
  column 0 2 0 2 [(2,4,1008),(1,4,-576)] +
  column 0 1 3 0 [(4,5,-64),(3,5,-48),(2,5,-32),(1,5,-8)] +
  column 0 1 2 1 [(3,4,576),(2,4,-24),(1,4,96)] +
  column 0 1 1 2 [(2,3,-1152),(1,3,234)] +
  column 0 1 0 3 [(1,2,432)] +
  column 0 0 4 0 [(4,4,16)] +
  column 0 0 3 1 [(3,3,-144),(2,3,96),(1,3,-24)] +
  column 0 0 2 2 [(2,2,252),(1,2,-144)] +
  column 0 0 1 3 [(1,1,-54)]

theorem eq4 : verify stepRadix (step 3 q3) table4 = true := by decide +kernel
def q4 := replaceForm stepRadix (step 3 q3) table4 eq4

def table5 : Witness :=
  column 0 5 0 0 [(5,10,32)] +
  column 0 4 1 0 [(5,9,-160),(4,9,-160),(3,9,80),(2,9,-20),(1,9,2)] +
  column 0 4 0 1 [(4,8,960),(3,8,-960),(2,8,480),(1,8,-96)] +
  column 0 3 2 0 [(5,8,320),(4,8,480),(3,8,120),(2,8,-180),(1,8,44)] +
  column 0 3 1 1 [(4,7,-3360),(3,7,480),(2,7,1020),(1,7,-468)] +
  column 0 3 0 2 [(3,6,7200),(2,6,-8640),(1,6,3168)] +
  column 0 2 3 0 [(5,7,-320),(4,7,-480),(3,7,-360),(1,7,88)] +
  column 0 2 2 1 [(4,6,4320),(3,6,720),(2,6,540),(1,6,-828)] +
  column 0 2 1 2 [(3,5,-15120),(2,5,8100)] +
  column 0 2 0 3 [(2,4,12960),(1,4,-9504)] +
  column 0 1 4 0 [(5,6,160),(4,6,160),(3,6,160),(2,6,80),(1,6,16)] +
  column 0 1 3 1 [(4,5,-2400),(3,5,240),(2,5,-1200)] +
  column 0 1 2 2 [(3,4,9720),(2,4,-4860),(1,4,2484)] +
  column 0 1 1 3 [(2,3,-11340),(1,3,4212)] +
  column 0 1 0 4 [(1,2,2592)] +
  column 0 0 5 0 [(5,5,-32)] +
  column 0 0 4 1 [(4,4,480),(3,4,-480),(2,4,240),(1,4,-48)] +
  column 0 0 3 2 [(3,3,-1800),(2,3,2160),(1,3,-792)] +
  column 0 0 2 3 [(2,2,1620),(1,2,-1188)] +
  column 0 0 1 4 [(1,1,-162)]

theorem eq5 : verify stepRadix (step 4 q4) table5 = true := by decide +kernel
def q5 := replaceForm stepRadix (step 4 q4) table5 eq5

def table6 : Witness :=
  column 0 6 0 0 [(6,12,64)] +
  column 0 5 1 0 [(6,11,-384),(5,11,-480),(4,11,320),(3,11,-120),(2,11,24),(1,11,-2)] +
  column 0 5 0 1 [(5,10,2880),(4,10,-3840),(3,10,2880),(2,10,-1152),(1,10,192)] +
  column 0 4 2 0 [(6,10,960),(5,10,1920),(4,10,400),(3,10,-1200),(2,10,604),(1,10,-104)] +
  column 0 4 1 1 [(5,9,-12960),(4,9,2880),(3,9,7560),(2,9,-7224),(1,9,2034)] +
  column 0 4 0 2 [(4,8,37440),(3,8,-69120),(2,8,52416),(1,8,-14976)] +
  column 0 3 3 0 [(6,9,-1280),(5,9,-2880),(4,9,-2400),(3,9,720),(2,9,1168),(1,9,-528)] +
  column 0 3 2 1 [(5,8,23040),(4,8,8160),(3,8,-2880),(2,8,-11280),(1,8,6240)] +
  column 0 3 1 2 [(4,7,-115200),(3,7,104760),(2,7,-8136),(1,7,-16164)] +
  column 0 3 0 3 [(3,6,155520),(2,6,-252288),(1,6,114048)] +
  column 0 2 4 0 [(6,8,960),(5,8,1920),(4,8,2320),(3,8,960),(2,8,-464),(1,8,-416)] +
  column 0 2 3 1 [(5,7,-20160),(4,7,-7680),(3,7,-13680),(2,7,6576),(1,7,3504)] +
  column 0 2 2 2 [(4,6,127440),(3,6,-71280),(2,6,43848),(1,6,-29808)] +
  column 0 2 1 3 [(3,5,-275400),(2,5,254232),(1,5,-48492)] +
  column 0 2 0 4 [(2,4,160704),(1,4,-134784)] +
  column 0 1 5 0 [(6,7,-384),(5,7,-480),(4,7,-640),(3,7,-480),(2,7,-192),(1,7,-32)] +
  column 0 1 4 1 [(5,6,8640),(4,6,-1440),(3,6,8640),(2,6,-96),(1,6,576)] +
  column 0 1 3 2 [(4,5,-59040),(3,5,49680),(2,5,-49392),(1,5,10512)] +
  column 0 1 2 3 [(3,4,142560),(2,4,-127440),(1,4,56160)] +
  column 0 1 1 4 [(2,3,-107568),(1,3,54918)] +
  column 0 1 0 5 [(1,2,15552)] +
  column 0 0 6 0 [(6,6,64)] +
  column 0 0 5 1 [(5,5,-1440),(4,5,1920),(3,5,-1440),(2,5,576),(1,5,-96)] +
  column 0 0 4 2 [(4,4,9360),(3,4,-17280),(2,4,13104),(1,4,-3744)] +
  column 0 0 3 3 [(3,3,-19440),(2,3,31536),(1,3,-14256)] +
  column 0 0 2 4 [(2,2,10044),(1,2,-8424)] +
  column 0 0 1 5 [(1,1,-486)]

theorem eq6 : verify stepRadix (step 5 q5) table6 = true := by decide +kernel
def q6 := replaceForm stepRadix (step 5 q5) table6 eq6

def shortQ : List Witness := [q0,q1,q2,q3,q4,q5,q6]

def shortWeighted (order : ℕ) (op : List Witness) : Witness :=
  ((List.range (order+1)).map (fun i =>
    op[i]! * (((1:Witness)*B)^(order-i)*shortQ[i]!))).foldl (· + ·) 0 |>.reduce

def shortRhs := d * shortWeighted 6 P
def shortDown :=
  dm * (A*shortWeighted 5 dn.tail - (9 : Witness)*dn[0]!*e₀*e₃*B^4)

end Cue.Packed.Model
