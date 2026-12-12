import LengthGrowth.ActualFlow.ShortSamples
import LengthGrowth.ActualFlow.ShortLast

noncomputable section
namespace LengthGrowth.RotatingFront.Short.Packed
open Tail Matching Signed

/-- Exact numerators at the central node, with denominator 2^128. -/
def startY : Fin 5 → ℤ :=
  ![0,-809035527403023281106366189113116557190,0,0,
    39144488583636033607224698318675318085]

def startW : Fin 2 → Fin 5 → ℤ :=
  ![![0,-33079*2^88,0,0,-1473659*2^88],
    ![0,-1691909*2^88,0,0,-181365*2^88]]

/-- Exact numerators at physical arclength 48. -/
def stopY : Fin 5 → ℤ :=
  ![340281884264854362388270563355605039409,
    1160281808601188942124929012847700,
    170140423844918410428251675001569974679,
    -39144312739956820668417646887661938591,
    39144488583636033607224698318675318085]

def stopW : Fin 2 → Fin 5 → ℤ :=
  ![![-34816308823431967665493652501301647180,
      287815867656092157795929274008231549093,
      167275803099468113747353741978852309190,
      118217249866001626371119361893139340160,
      -456075370088313552631892126203904],
    ![-203016879221777975701074956605578764257,
      -34816082638361598175212196044988601007,
      -16708884143943964072341564472767812670,
      143921456499530534607793691074796688458,
      -56129748806248248389269916221440]]

def evalAt (y : VectorP) (u : ℤ) : Fin 5 → ℤ := fun i => (y i).eval u

theorem sample_int (y : VectorP) (u : ℤ) (i : Fin 5) :
    sample y (u:ℝ) i = (evalAt y u i : ℝ)/(grid:ℝ) := by
  unfold sample scale value evalAt
  change (y i).eval₂ (Int.castRingHom ℝ) (Int.castRingHom ℝ u) / (grid:ℝ) = _
  rw [Polynomial.eval₂_at_apply]
  rfl

theorem at_zero (y : VectorP) (i : Fin 5) :
    sample y 0 i = (evalAt y 0 i : ℝ)/(grid:ℝ) := by
  simpa only [Int.cast_zero] using sample_int y 0 i

theorem at_one (y : VectorP) (i : Fin 5) :
    sample y 1 i = (evalAt y 1 i : ℝ)/(grid:ℝ) := by
  simpa only [Int.cast_one] using sample_int y 1 i

theorem sample_join {a b : VectorP} (h : evalAt a 1 = evalAt b 0) :
    sample a 1 = sample b 0 := by
  funext i
  rw [at_one,h,at_zero]

theorem response_join {a b : FrameP} (h : ∀ j, evalAt (a j) 1 = evalAt (b j) 0) :
    response a 1 = response b 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [response_apply,response_apply,sample_join (h 0),sample_join (h 1)]

theorem sample_last {y : VectorP} {w : FrameP} (hy : evalAt y 1 = stopY)
    (hw : ∀ j, evalAt (w j) 1 = stopW j) :
    sample y 1 = Y48 ∧ response w 1 = W48 := by
  have a : sample (w 0) 1 = W48Left := by
    funext i
    rw [at_one,hw]
    fin_cases i <;> norm_num [stopW,grid,W48Left]
  have b : sample (w 1) 1 = W48Right := by
    funext i
    rw [at_one,hw]
    fin_cases i <;> norm_num [stopW,grid,W48Right]
  constructor
  · funext i
    rw [at_one,hy]
    fin_cases i <;> norm_num [stopY,grid,Y48]
  · apply ContinuousLinearMap.ext
    intro v
    rw [response_apply,a,b,W48_apply]

def initialState (v : V2) : State :=
  ![0,seedP + (-33079 / 2^40)*v 0 + (-1691909 / 2^40)*v 1,
    0,0,seedW + (-1473659 / 2^40)*v 0 + (-181365 / 2^40)*v 1]

theorem initial_flip (v : V2) : flip (initialState v) = initialState v := by
  funext i
  fin_cases i <;> simp [Matching.flip,initialState]

theorem sample_first {y : VectorP} {w : FrameP}
    (hy : evalAt y 0 = startY) (hw : ∀ j, evalAt (w j) 0 = startW j) (v : V2) :
    sample y 0 + response w 0 v = initialState v := by
  funext i
  rw [response_apply,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    at_zero,at_zero,at_zero,hy,hw,hw]
  fin_cases i <;> norm_num [startY,startW,initialState,seedP,seedW,grid] <;> ring

end LengthGrowth.RotatingFront.Short.Packed
#print axioms LengthGrowth.RotatingFront.Short.Packed.sample_join
#print axioms LengthGrowth.RotatingFront.Short.Packed.sample_last
#print axioms LengthGrowth.RotatingFront.Short.Packed.sample_first
