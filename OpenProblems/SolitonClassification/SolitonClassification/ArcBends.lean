import SolitonClassification.ArcCount
import SolitonClassification.ArcFourth
import SolitonClassification.ArcCoefficients

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {m : Marked} {A : ℝ}

theorem law {a b c f g h : ℝ}
    (p : |a|≤12*A^4) (q : |b|≤12*A^3) (r : |c|≤3*A^2) :
    |a*f+b*g-c*h|≤12*A^4*|f|+12*A^3*|g|+3*A^2*|h| := by
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  simp only [abs_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right p (abs_nonneg _))
    (mul_le_mul_of_nonneg_right q (abs_nonneg _))) (mul_le_mul_of_nonneg_right r (abs_nonneg _))

def curvatureJet (h : m.Small A) : Jet A where
  f := m.curve.k
  g := m.curve.v
  h := second m
  k := m.jerk
  l := fourth m
  df := m.curve.dk
  dg := m.v_rate
  dh := m.jerk_rate
  dk := fourth_rate m
  cont := fourth_cont m
  pos := zero_lt_one.trans_le h.one
  law s := by
    obtain ⟨a,_,b,_,c⟩ := factors h.one (h.k s) (h.v s) (h.along s) (h.across s)
    convert law (f:=m.curve.k s) (g:=m.curve.v s) (h:=second m s) a b c using 2
    unfold fourth
    rw [h.anchor.scale]
    ring

def derivativeJet (h : m.Small A) : Jet A where
  f := m.curve.v
  g := second m
  h := m.jerk
  k := fourth m
  l := fifth m
  df := m.v_rate
  dg := m.jerk_rate
  dh := fourth_rate m
  dk := fifth_rate m
  cont := fifth_cont m
  pos := zero_lt_one.trans_le h.one
  law s := by
    obtain ⟨_,a,_,b,c⟩ := factors h.one (h.k s) (h.v s) (h.along s) (h.across s)
    unfold fifth
    rw [h.anchor.scale,mul_one]
    exact law a b c

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.curvatureJet
#print axioms ClosedSimilarity.ShapeMoments.Shooting.derivativeJet
