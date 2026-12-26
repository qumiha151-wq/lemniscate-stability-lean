import SolitonClassification.NearMinimum.FrozenRigidity

/-! # Explicit secant law near the cut and vanishing of all four terminal variations -/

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
def unpack (X : ℝ → Vector4) : Leg :=
  ⟨fun t => X t 0,fun t => X t 1,fun t => X t 2,fun t => X t 3⟩

theorem parts (g : Continuous X) : Past.ContinuousLeg (unpack X) :=
  ⟨(continuous_apply 0).comp g,(continuous_apply 1).comp g,
    (continuous_apply 2).comp g,(continuous_apply 3).comp g⟩

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem back_at (b : Back d w z Y) (m : x≤0) :
    Tendsto (fun n => finish d w z n x) atTop (𝓝 (Y x)) := by
  refine Windows.Limit.moving b tendsto_const_nhds ?_
  filter_upwards [p.left.long.eventually (eventually_ge_atTop (-x))] with n i
  exact ⟨neg_le.mp i,m⟩

theorem back_sum (b : Back d w z Y) : (unpack Y).total 0=0 := by
  have u := p.back_at b le_rfl
  have h := ((u.apply_nhds 0).add (u.apply_nhds 1)).add (u.apply_nhds 2)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [p.exact] with n m
  simp only [finish,add_zero]
  exact m.2.1.symm

theorem back_bound (b : Back d w z Y) : Past.Bounded (unpack Y) := by
  intro x i
  have h := p.back_at b i
  refine ⟨le_of_tendsto (h.apply_nhds 0).abs ?_,le_of_tendsto (h.apply_nhds 1).abs ?_,
    le_of_tendsto (h.apply_nhds 2).abs ?_⟩ <;>
    filter_upwards [p.bound,p.left.long.eventually (eventually_ge_atTop (-x))] with n m j <;>
    have c : w.duration n+x∈Icc 0 (w.duration n) :=
      ⟨by linarith only [j],by linarith only [i]⟩
  · exact (m.components c).1.trans (by rw [one_mul];exact envelope_le c)
  · exact (m.components c).2.1.trans (by rw [one_mul];exact envelope_le c)
  exact (m.components c).2.2.trans (by rw [one_mul];exact envelope_le c)

theorem back_decay (b : Back d w z Y) : Tendsto (unpack Y).G atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨M,y,k⟩ := p.interior (_root_.half_pos e)
  filter_upwards [eventually_le_atBot (-M)] with x j
  have h := p.back_at b (j.trans (neg_nonpos.mpr y.le))
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (le_of_tendsto (h.apply_nhds 3).abs ?_) (half_lt_self e)
  filter_upwards [k,p.left.long.eventually (eventually_ge_atTop (M-x))] with n m l
  exact (m (w.duration n+x) (by linarith only [l]) (by linarith only [j])).le

end Aligned
end Compare
end Passage

end

/-! ## An explicit formula for the full variation in the terminal window -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem back_linear (b : Back d w z Y) (g : Inlet q (Excess.flip σ v)) :
    Past.Linear v (4*U/3) (unpack Y) := by
  constructor <;> intro t i <;> have a := hasDerivAt_pi.mp (p.back_d b g i)
  · apply (a 0).congr_deriv
    simp [linear,field,Lift.orient,unpack,Past.velocity,Past.track]
  · apply (a 1).congr_deriv
    simp [linear,field,Lift.orient,unpack,Past.velocity,Past.track,cubic];ring
  · apply (a 2).congr_deriv
    simp [linear,field,Lift.orient,unpack,Past.velocity,Past.track];ring
  apply (a 3).congr_deriv
  simp [linear,field,Lift.orient,unpack,Past.velocity,Past.track];ring

theorem back_formula (b : Back d w z Y) (g : Inlet q (Excess.flip σ v)) (m : x≤0) :
    Y x=(4*U/3*x) • (Past.velocity v).state x := by
  have c : Calm v := by
    have a := flip_calm p.left.sign g.toCalm
    have j : Excess.flip σ (Excess.flip σ v)=v := by
      funext i
      fin_cases i <;> simp [Excess.flip,←mul_assoc,←sq,p.left.sign]
    rwa [j] at a
  have h := (p.back_linear b g).rigid c (parts (Windows.Limit.cont b))
    (p.back_bound b) (p.back_decay b) (p.back_sum b) m
  funext i
  have k := congrFun h i
  fin_cases i <;> simpa [Leg.state,Past.fixed,unpack,sub_eq_zero] using k

theorem early_terminal (b : Back d w z Y) :
    Tendsto (fun n => start d w z n (w.duration n)) atTop (𝓝 0) := by
  obtain ⟨v,g,_⟩ := p.left.at_exit
  have k := p.back_at b le_rfl
  rw [p.back_formula b g le_rfl,mul_zero,zero_smul] at k
  simpa [finish] using k

end Aligned
end Compare
end Passage

end

/-! ## Endpoint rigidity for the full sequence in the original jet convention -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}
/-- Sequential uniqueness in the convenient form used for varying legs. -/
theorem unique_limit {E : Type} [MetricSpace E] {f : ℕ → E} {y : E}
    (h : ∀ j : ℕ → ℕ, StrictMono j → ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => f (j (k n))) atTop (𝓝 y)) : Tendsto f atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  by_contra w
  rw [not_eventually] at w
  obtain ⟨j,a,g⟩ := extraction_of_frequently_atTop w
  obtain ⟨k,_,l⟩ := h j a
  obtain ⟨n,h⟩ := (Metric.tendsto_nhds.mp l ε p).exists
  exact g (k n) h

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem terminal_window (g : Inlet q (Excess.flip σ v))
    (k : Tendsto t atTop (𝓝 x)) (m : x≤0) (r : ∀ᶠ n in atTop, t n≤0) :
    Tendsto (fun n => finish d w z n (t n)) atTop
      (𝓝 ((4*U/3*x) • (Past.velocity v).state x)) := by
  apply unique_limit
  intro j i
  obtain ⟨l,s,X,Y,h⟩ := (p.sub i.tendsto_atTop).extract
  have y := (i.comp s).tendsto_atTop
  have a := p.sub y
  refine ⟨l,s,?_⟩
  rw [←a.back_formula h.last g m]
  refine Windows.Limit.moving h.last (k.comp y) ?_
  have b := (p.left.long.atTop_add k).eventually (eventually_ge_atTop 0)
  filter_upwards [y.eventually r,y.eventually b] with n u e
  exact ⟨neg_le_iff_add_nonneg.mpr (by rw [add_comm];exact e),u⟩

theorem terminal_delta :
    Tendsto (fun n => start d w z n (w.duration n)) atTop (𝓝 0) := by
  apply unique_limit
  intro j i
  obtain ⟨l,s,_,_,h⟩ := (p.sub i.tendsto_atTop).extract
  exact ⟨l,s,(p.sub (i.comp s).tendsto_atTop).early_terminal h.last⟩

theorem terminal (g : Inlet q (Excess.flip σ v)) :
    Vary d w.terminal z.terminal v 0 := by
  refine ⟨Lift.same_exit p.left g,Lift.same_exit p.right g,?_⟩
  have a := (Lift.orient_c.tendsto _).comp p.terminal_delta
  rw [show Lift.orient 0=0 by funext i;fin_cases i <;> simp [Lift.orient]] at a
  refine a.congr' ?_
  filter_upwards [p.left.section_data] with n u
  have e : stretch w z n*w.duration n=z.duration n := div_mul_cancel₀ _ u.positive.ne'
  funext i
  fin_cases i <;> simp [Lift.orient,start,Leg.state,jump,gap,e,Family.terminal,Leg.jet,
    div_eq_inv_mul]
  ring

end Aligned
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.back_decay
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.back_sum
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.back_formula
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.early_terminal
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.terminal_window
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.terminal
