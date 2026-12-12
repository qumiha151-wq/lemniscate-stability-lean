import LengthGrowth.ActualFlow.ShortRows0
import LengthGrowth.ActualFlow.ShortRows1
import LengthGrowth.ActualFlow.ShortRows2
import LengthGrowth.ActualFlow.ShortRows3
import LengthGrowth.ActualFlow.ShortRows4
import LengthGrowth.ActualFlow.ShortRows5
import LengthGrowth.ActualFlow.ShortRows6
import LengthGrowth.ActualFlow.ShortRows7
import LengthGrowth.ActualFlow.ShortFinish
import Mathlib.Tactic.IntervalCases

namespace LengthGrowth.RotatingFront.Short.Packed.Table

def data : ℕ → Raw
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | 7 => p7
  | 8 => p8
  | 9 => p9
  | 10 => p10
  | 11 => p11
  | 12 => p12
  | 13 => p13
  | 14 => p14
  | 15 => p15
  | 16 => p16
  | 17 => p17
  | 18 => p18
  | 19 => p19
  | 20 => p20
  | 21 => p21
  | 22 => p22
  | 23 => p23
  | 24 => p24
  | 25 => p25
  | 26 => p26
  | 27 => p27
  | 28 => p28
  | 29 => p29
  | 30 => p30
  | 31 => p31
  | 32 => p32
  | 33 => p33
  | 34 => p34
  | 35 => p35
  | 36 => p36
  | 37 => p37
  | 38 => p38
  | 39 => p39
  | 40 => p40
  | 41 => p41
  | 42 => p42
  | 43 => p43
  | 44 => p44
  | 45 => p45
  | 46 => p46
  | 47 => p47
  | 48 => p48
  | 49 => p49
  | 50 => p50
  | 51 => p51
  | 52 => p52
  | 53 => p53
  | 54 => p54
  | 55 => p55
  | 56 => p56
  | 57 => p57
  | 58 => p58
  | 59 => p59
  | 60 => p60
  | 61 => p61
  | 62 => p62
  | 63 => p63
  | _ => p63

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem verified (i : ℕ) (hi : i < 64) : (data i).Valid i := by
  interval_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
  · exact valid48
  · exact valid49
  · exact valid50
  · exact valid51
  · exact valid52
  · exact valid53
  · exact valid54
  · exact valid55
  · exact valid56
  · exact valid57
  · exact valid58
  · exact valid59
  · exact valid60
  · exact valid61
  · exact valid62
  · exact valid63

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

theorem joined (i : ℕ) (hi : i < 63) : (data i).join (data (i+1)) := by
  have h : ∀ j : Fin 63, (data j.val).join (data (j.val+1)) := by decide +kernel
  exact h ⟨i,hi⟩

theorem starts : (data 0).first := by decide +kernel
theorem ends : (data 63).last := by decide +kernel
theorem middle : halfTest ((data 10).y 0) := by decide +kernel

/-- Existence of a symmetric rotating profile with three simple
curvature zeros and a quantitative exponential tail. -/
theorem rotating_front : Front := Raw.finish data verified joined starts ends middle

end LengthGrowth.RotatingFront.Short.Packed.Table

#print axioms LengthGrowth.RotatingFront.Short.Packed.Table.verified
#print axioms LengthGrowth.RotatingFront.Short.Packed.Table.joined
#print axioms LengthGrowth.RotatingFront.Short.Packed.Table.rotating_front
