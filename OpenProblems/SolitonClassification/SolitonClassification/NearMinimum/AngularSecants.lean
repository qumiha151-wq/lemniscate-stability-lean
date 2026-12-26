import SolitonClassification.NearMinimum.RadialAngle

/-! # The terminal time-stretch term makes no contribution to the total angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}
variable {β L : ℝ}

def angleGap (d : ℕ → ℝ) (w z : Family) (n : ℕ) (x : ℝ) :=
  (Center.angle (z.f n) (stretch w z n*x)-Center.angle (w.f n) x)/d n

def turning (d : ℕ → ℝ) (w z : Family) (n : ℕ) (x : ℝ) :=
  (jump d w z n).k x+speed (stretch w z n) (d n)*(z.f n).k (stretch w z n*x)

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem angle_control :
    ∃ C, Integral.Controlled w.duration (angleGap d w z) (turning d w z) C := by
  obtain ⟨H,m,k⟩ := p.data
  refine ⟨1+H*H,p.left.long,by positivity,?_⟩
  filter_upwards [k] with n h
  have r (x : ℝ) (i : 0≤x) := (h.second.dk (stretch w z n*x)
    (mul_nonneg h.pos.le i)).comp x (hasDerivAt_const_mul (stretch w z n))
  refine ⟨fun x i => ((h.dk i.1).continuousAt.add
    ((r x i.1).continuousAt.const_mul _)).continuousWithinAt,?_⟩
  intro x i
  have a := (h.second.angle (mul_nonneg h.pos.le i.1)).comp x
    (hasDerivAt_const_mul (stretch w z n))
  refine ⟨((a.sub (h.first.angle i.1)).div_const (d n)).congr_deriv ?_,?_⟩
  · simp only [turning,jump,gap,speed]
    ring
  have b := (h.gap_bound.components i).1
  have l : |(z.f n).k (stretch w z n*x)|≤H*envelope (w.duration n) x := by
    rw [←Real.sqrt_sq_eq_abs]
    refine le_trans (Real.sqrt_le_sqrt ?_) (h.other_cap x i)
    unfold Leg.size
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul,jump]
  linarith only [b,mul_le_mul h.stretch l (abs_nonneg _) m.le]

theorem turn_front (f : Front d w z X) :
    Integral.Matches (turning d w z) (Center.angle (unpack X)) (unpack X).k := by
  have a := (p.straight f).cont.k.continuousOn (s:=Ici 0)
  refine ⟨a,?_⟩
  intro x i
  refine ⟨Center.angle_d a i,?_⟩
  have k := p.ratio.mul_const x
  rw [one_mul] at k
  have h := Lift.center p.right tendsto_id k i
    (p.exact.mono fun _ e => mul_nonneg e.1.pos.le i)
  have y := ((p.front_at f i).apply_nhds 0).add (p.rate.mul (h.apply_nhds 0))
  simp only [Matrix.cons_val_zero,mul_zero,add_zero] at y
  exact y

end Aligned
end Compare
end Passage

end

/-! ## The terminal variation integrates to zero, leaving only the center angle -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}
variable {β L : ℝ}

/-- The terminal density is a total derivative in backward time. -/
def lateAngle (v : Vector4) (β x : ℝ) := β*(x*(returning v).k x)
def lateRate (v : Vector4) (β x : ℝ) :=
  β*(-x)*(returning v).v x+β*(returning v).k x

theorem late_d (v : Vector4) (β x : ℝ) :
    HasDerivAt (lateAngle v β) (lateRate v β x) x := by
  apply (((hasDerivAt_id' x).mul (returning_d v x)).const_mul β).congr_deriv
  unfold lateRate;ring

theorem late_c (v : Vector4) (β : ℝ) : Continuous (lateRate v β) := by
  have h : Continuous (returning v).v :=
    (continuous_apply 1).comp ((travel_d 0 0 v).cont.comp continuous_neg)
  exact ((continuous_const.mul continuous_id.neg).mul h).add
    (continuous_const.mul (returning_c v))

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem turn_back (g : Inlet q (Excess.flip σ v)) :
    Integral.Matches (Integral.reflect w.duration (turning d w z))
      (lateAngle v (4*U/3)) (lateRate v (4*U/3)) := by
  refine ⟨(late_c _ _).continuousOn,?_⟩
  intro x i
  refine ⟨late_d _ _ _,?_⟩
  have j := neg_nonpos.mpr i
  have h := p.terminal_window g (tendsto_const_nhds (x:= -x)) j (Eventually.of_forall fun _ => j)
  have k := p.ratio.mul_const (-x)
  rw [one_mul] at k
  have y := Lift.exit p.right (Lift.same_exit p.right g) tendsto_id k j
    (p.exact.mono fun _ e => mul_nonpos_of_nonneg_of_nonpos e.1.pos.le j)
  have b := (h.apply_nhds 0).add (p.rate.mul (y.apply_nhds 0))
  refine b.congr' ?_
  filter_upwards [p.left.section_data] with n a
  have e : stretch w z n*w.duration n=z.duration n := div_mul_cancel₀ _ a.positive.ne'
  simp only [Integral.reflect,turning,finish,sub_eq_add_neg,mul_add,e]
  rfl

theorem angle_delta (f : Front d w z X)
    (k : Tendsto (Center.angle (unpack X)) atTop (𝓝 L)) :
    Tendsto (fun n => (z.angle n-w.angle n)/d n) atTop (𝓝 L) := by
  obtain ⟨v,g,_⟩ := p.left.at_exit
  obtain ⟨_,_,b⟩ := p.left.incoming_bound g
  obtain ⟨_,h⟩ := p.angle_control
  have y := (linear_decay b).const_mul (4*U/3)
  rw [mul_zero] at y
  have e := h.ends (p.turn_front f) (p.turn_back g) (L:=L) (M:=0)
    (by simp only [Center.angle_zero,sub_zero];exact k)
    (by simp only [lateAngle,zero_mul,mul_zero,sub_zero];exact y)
  rw [add_zero] at e
  refine e.congr' ?_
  filter_upwards [p.left.section_data] with n a
  have l : stretch w z n*w.duration n=z.duration n := div_mul_cancel₀ _ a.positive.ne'
  simp [angleGap,Family.angle,l]

theorem angle_vary (f : Front d w z X)
    (k : Tendsto (Center.angle (unpack X)) atTop (𝓝 L)) :
    ∃ x, Vary d w.angle z.angle x L := by
  obtain ⟨x,h,j⟩ := p.left.both_angles p.right
  exact ⟨x,Vary.of_real h j (p.angle_delta f k)⟩

end Aligned
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.angle_control
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.turn_front
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.turn_back
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.angle_vary
