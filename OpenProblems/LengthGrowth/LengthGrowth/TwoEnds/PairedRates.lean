import LengthGrowth.TwoEnds.VelocityMap

/-! # Opposite signs in the two weighted length equations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {Y : Fields} {f : ℝ → LowJet}

variable (P : SpeedMap a l η B) (Q : SpeedMap a m η B)

theorem SpeedMap.path (h : Follows Y f) :
    Continuous (fun t => speed a l η t (f t)) ∧
      ⇑(P.T Y) =ᵐ[half] fun t => speed a l η t (f t) := by
  refine ⟨P.continuous.comp (continuous_id.prodMk h.1),?_⟩
  filter_upwards [P.formula Y,h.2] with t e k
  rw [e,show f t = lowField Y.1 t from funext k]

def pairRate : PairFields →L[ℝ] Speeds := P.T.prodMap (-Q.T)

theorem pair_bound (b : 0 ≤ B) (h : 1 ≤ R) (p : l ≤ 2*R) (q : m ≤ 2*R) :
    ‖pairRate P Q‖ ≤ 2 * B * sqrt R := by
  have j (s : ℝ) (k : s ≤ 2*R) : B * sqrt s ≤ 2 * B * sqrt R := by
    have r : sqrt s ≤ 2*sqrt R := by
      rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by linarith)]
      linarith
    exact (mul_le_mul_of_nonneg_left r b).trans_eq (by ring)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Y
  change ‖(P.T Y.1,-Q.T Y.2)‖ ≤ _
  rw [Prod.norm_def,norm_neg]
  exact max_le (((P.T.le_of_opNorm_le (P.bound.trans (j _ p))) _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le Y) (by positivity)))
    (((Q.T.le_of_opNorm_le (Q.bound.trans (j _ q))) _).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le Y) (by positivity)))

def loadRates (a : Profile) (l m η t : ℝ) (d : Paths) : Targets :=
  (speed a l η t d.1,-speed a m η t d.2)

def traceSpeed (b : Speeds) (t : ℝ) : Targets := (b.1 t,b.2 t)

theorem pair_path {Z : PairFields} {g : ℝ → LowJet} (p : Follows Z.1 f) (q : Follows Z.2 g) :
    Continuous (fun t => loadRates a l m η t (f t,g t)) ∧
      traceSpeed (pairRate P Q Z) =ᵐ[half] fun t => loadRates a l m η t (f t,g t) := by
  obtain ⟨c,r⟩ := P.path p
  obtain ⟨d,s⟩ := Q.path q
  refine ⟨c.prodMk d.neg,?_⟩
  filter_upwards [r,s,Lp.coeFn_neg (Q.T Z.2)] with t h e k
  change (P.T Z.1 t,(-Q.T Z.2) t) = _
  rw [h,k,Pi.neg_apply,e]
  rfl

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.SpeedMap.path
#print axioms LengthGrowth.TwoEnds.Motion.pair_bound
#print axioms LengthGrowth.TwoEnds.Motion.pair_path
