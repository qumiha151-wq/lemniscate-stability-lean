import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.GCongr
import LengthGrowth.ActualFlow.GrowthEquivalence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Compact minimization of weighted scalar variation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def tv (p : ℝ) (f : ℝ → ℝ) := ∫ s in 0..p, |deriv f s|
def diff (f : ℝ → ℝ) (h s : ℝ) := |f (s+h)-f s|/h
def mean (p h : ℝ) (f : ℝ → ℝ) := ∫ s in 0..p,diff f h s

theorem finite (d : LipschitzWith k f) (a b : ℝ) :
    IntervalIntegrable (fun s => |deriv f s|) volume a b :=
  d.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv.abs

theorem displacement (d : LipschitzWith k f) (x y : ℝ) :
    (∫ t in x..y,deriv f t)=f y-f x :=
  d.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

theorem tv_pos (h : 0≤p) (f : ℝ → ℝ) : 0≤tv p f :=
  intervalIntegral.integral_nonneg h (fun _ _ => abs_nonneg _)

theorem cont (d : Continuous f) (h : ℝ) : Continuous (diff f h) := by
  unfold diff;fun_prop

theorem shifted (z : Function.Periodic f p) : Function.Periodic (deriv f) p := by
  intro x
  have e : (fun s => f (s+p))=f := funext z
  rw [←deriv_comp_add_const f p x,e]

theorem endpoint (d : LipschitzWith k f) (h : a≤b) :
    |f b-f a|≤∫ s in a..b, |deriv f s| := by
  rw [←displacement d a b]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm h (f:=deriv f) (μ:=volume)
end Variation

end

/-! ## Integrating increments of a primitive over one period -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem lap (t : ℝ) (z : Function.Periodic f p)
    (d : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ s in 0..p,(∫ x in s..s+t,f x))=t*(∫ s in 0..p,f s) := by
  let F (x) := ∫ y in 0..x,f y
  have i : Continuous F := intervalIntegral.continuous_primitive d 0
  have c (s) : (∫ x in s..s+t,f x)=F (s+t)-F s :=
    (intervalIntegral.integral_interval_sub_left (d 0 _) (d 0 _)).symm
  have w (s) : F (s+p)=F s+F p := by
    unfold F
    rw [←intervalIntegral.integral_add_adjacent_intervals (d 0 s) (d s (s+p)),
      z.intervalIntegral_add_eq s 0,zero_add]
  simp_rw [c]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
    (i.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,zero_add,add_comm p t]
  have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (i.intervalIntegrable 0 p) (i.intervalIntegrable p (t+p))
  have l := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (i.intervalIntegrable 0 t) (i.intervalIntegrable t (t+p))
  have q : (∫ x in p..t+p,F x)=(∫ x in 0..t,F x)+t*F p := by
    have g := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) F p
    rw [zero_add] at g
    rw [←g]
    simp_rw [w]
    rw [intervalIntegral.integral_add (i.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  change _=t*F p
  linarith only [j,l,q]

theorem mean_le (e : 0≤p) (v : 0<h) (d : LipschitzWith k f) (z : Function.Periodic f p) :
    mean p h f≤tv p f := by
  have i := finite d
  have t : Function.Periodic (fun s => |deriv f s|) p := fun s =>
    congrArg abs (shifted z s)
  have c : Continuous (fun s => ∫ x in s..s+h,|deriv f x|) := by
    have a := intervalIntegral.continuous_primitive i 0
    convert! (a.comp (continuous_id'.add (continuous_const (y:=h)))).sub a using 1
    exact funext fun s => (intervalIntegral.integral_interval_sub_left (i 0 (s+h)) (i 0 s)).symm
  unfold mean diff
  rw [intervalIntegral.integral_div, div_le_iff₀ v,mul_comm,tv,←lap h t i]
  exact intervalIntegral.integral_mono_on e (by have := d.continuous;apply Continuous.intervalIntegrable;fun_prop)
    (c.intervalIntegrable _ _) (fun s _ => endpoint d (le_add_of_nonneg_right v.le))

end Variation

end

/-! ## The one-sided displacement limit recovers exact total variation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem diff_bound (d : LipschitzWith k f) (v : 0<h) (s : ℝ) : ‖diff f h s‖ ≤ k := by
  have b := d.dist_le_mul (s+h) s
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos v] at b
  rw [Real.norm_eq_abs,diff,abs_div,abs_abs,abs_of_pos v,div_le_iff₀ v]
  exact b

theorem mean_limit (p : ℝ) (d : LipschitzWith k f) :
    Tendsto (fun h => mean p h f) (𝓝[>] 0) (𝓝 (tv p f)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (k:ℝ))
    (Eventually.of_forall (fun h => (cont d.continuous h).aestronglyMeasurable)) _ intervalIntegrable_const
  · filter_upwards [d.ae_differentiableAt_real] with x hx
    intro _
    have i := (hx.hasDerivAt.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).abs
    apply i.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have v : 0<y := hy
    rw [smul_eq_mul,inv_mul_eq_div,abs_div,abs_of_pos v]
    rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact Eventually.of_forall (fun x _ => diff_bound d hy x)
end Variation

end

/-! ## Compactness of a box of periodic scalar functions -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def box (p : ℝ) (k : ℝ≥0) (M : ℝ) :=
  {f : ℝ → ℝ | LipschitzWith k f ∧ Function.Periodic f p ∧ ∀ s, |f s| ≤ M}

theorem compact (p : ℝ) (k : ℝ≥0) (M : ℝ) : IsCompact (box p k M) := by
  let R := {f : ℝ → ℝ | ∀ s, f s∈Icc (-M) M}
  have r : IsCompact R := isCompact_pi_infinite (s:=fun _ : ℝ => Icc (-M) M)
    (fun _ => isCompact_Icc)
  let L := ⋂ x : ℝ, ⋂ y : ℝ, {f : ℝ → ℝ | dist (f x) (f y) ≤ k*dist x y}
  let P := ⋂ x : ℝ, {f : ℝ → ℝ | f (x+p)=f x}
  have l : IsClosed L := isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const
  have a : IsClosed P := isClosed_iInter fun i =>
    isClosed_eq (continuous_apply (i+p)) (continuous_apply i)
  have eq : box p k M=R∩(L∩P) := by
    ext f
    simp only [box,R,L,P,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_Icc,abs_le,
      lipschitzWith_iff_dist_le_mul,Function.Periodic]
    tauto
  rw [eq]
  exact r.inter_right (l.inter a)

theorem evaluation (p : ℝ) (k : ℝ≥0) (M : ℝ) :
    Continuous (fun x : box p k M × ℝ => x.1.val x.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let A (x : box p k M × ℝ) := k*dist x.2 z.2 + dist (x.1.val z.2) (z.1.val z.2)
  have h : Continuous A := by
    have i : Continuous (fun x : box p k M × ℝ => x.1.val z.2) :=
      (continuous_apply z.2).comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_const.mul (continuous_snd.dist continuous_const)).add (i.dist continuous_const)
  have n : A z=0 := by simp [A]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g:=A) (fun _ => dist_nonneg) _ (n ▸ h.tendsto z)
  intro x
  exact (dist_triangle (x.1.val x.2) (x.1.val z.2) (z.1.val z.2)).trans
    (add_le_add (x.1.property.1.dist_le_mul _ _) le_rfl)
end Variation

end

/-! ## Lower semicontinuity and existence on Lipschitz boxes -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def penalty (p : ℝ) (w f u : ℝ → ℝ) :=
  ∫ x in 0..p, w x*(u x-f x)^2
def cost (p a : ℝ) (w f u : ℝ → ℝ) := a*tv p u+penalty p w f u

theorem continuous_mean (p h : ℝ) (k : ℝ≥0) (M : ℝ) :
    Continuous (fun x : box p k M => mean p h x.val) := by
  have c := evaluation p k M
  have v : Continuous (fun x : box p k M × ℝ => x.1.val (x.2+h)) :=
    c.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (x : box p k M) => diff x.val h) ((v.sub c).abs.div_const h) continuous_const

theorem continuous_penalty (p : ℝ) (k : ℝ≥0) (M : ℝ) (cw : Continuous w) (cf : Continuous f) :
    Continuous (fun x : box p k M => penalty p w f x.val) := by
  have c := evaluation p k M
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (x : box p k M) s => w s*(x.val s-f s)^2)
    (by
      change Continuous (fun x : box p k M × ℝ => w x.2*(x.1.val x.2 - f x.2)^2)
      exact (cw.comp continuous_snd).mul ((c.sub (cf.comp continuous_snd)).pow 2)) continuous_const

theorem lower (q : 0≤p) (r : 0≤a) (k : ℝ≥0) (M : ℝ) (cw : Continuous w) (cf : Continuous f) :
    LowerSemicontinuous (fun x : box p k M => cost p a w f x.val) := by
  intro x y hy
  have lim := (mean_limit p x.property.1).const_mul a |>.add_const (penalty p w f x.val)
  obtain ⟨h,j,z⟩ := ((lim.eventually (lt_mem_nhds hy)).and self_mem_nhdsWithin).exists
  have v := (continuous_mean p h k M).const_mul a |>.add (continuous_penalty p k M cw cf)
  filter_upwards [v.continuousAt.eventually (lt_mem_nhds j)] with b i
  exact lt_of_lt_of_le i (add_le_add (mul_le_mul_of_nonneg_left
    (mean_le q z b.property.1 b.property.2.1) r) le_rfl)

theorem exists_box (q : 0≤p) (r : 0≤a) (k : ℝ≥0) (m : 0≤M)
    (cw : Continuous w) (cf : Continuous f) :
    ∃ u ∈ box p k M, ∀ v∈box p k M, cost p a w f u ≤ cost p a w f v := by
  have : CompactSpace (box p k M) := isCompact_iff_compactSpace.mp (compact _ _ _)
  have z : (fun _ : ℝ => (0:ℝ))∈box p k M :=
    ⟨LipschitzWith.of_dist_le_mul (by intros;simp;positivity),fun _ => rfl,fun _ => by simpa using m⟩
  obtain ⟨u,_,h⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show (univ : Set (box p k M)).Nonempty from ⟨⟨_,z⟩,mem_univ _⟩)
    isCompact_univ ((lower q r k M cw cf).lowerSemicontinuousOn _)
  exact ⟨_,u.property,fun v hv => h (mem_univ (⟨v,hv⟩ : box p k M))⟩
end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.endpoint
#print axioms LengthGrowth.LongChords.Variation.mean_le
#print axioms LengthGrowth.LongChords.Variation.mean_limit
#print axioms LengthGrowth.LongChords.Variation.compact
#print axioms LengthGrowth.LongChords.Variation.evaluation
#print axioms LengthGrowth.LongChords.Variation.exists_box
