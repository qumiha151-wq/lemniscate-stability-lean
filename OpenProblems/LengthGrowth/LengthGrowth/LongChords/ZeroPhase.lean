import LengthGrowth.LongChords.ZeroModes

/-! # Geometric phase at moving slices of bounded dissipation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

def Axis.integral (w : Axis K ε m) := total (fun x => w.g x*w.root x)

def actual (p : Flow T K M) (s : ℝ) :=
  let z := dataAt p (p.phys s)
  prim (fun x => z.ρ x*√(√(stress2 z.u z.p x))) p.shape.period

theorem original_formula (p : Flow T K M) (i : s∈unitSeg) :
    actual p s=∫ x in 0..p.shape.period,
      speed (p.shape.position (p.phys s)) x/K*
        √(‖stress (p.shape.position (p.phys s)) x‖/K^2) := by
  apply intervalIntegral.integral_congr
  intro x _
  let r := curveAt p (p.phys s)
  have a : r.position=p.shape.position (p.phys s) := by
    change p.shape.position (max 0 _)=_
    rw [max_eq_right (p.within i).1]
  dsimp only
  rw [←a,←Geometry.radius r p.zoom]
  rfl

theorem sample_phase {a₀ : Sample P ε} (l : a₀.Component) (h : Size a₀ K) (ξ : ℝ) :
    (axis l h ξ).integral=prim (fun x => a₀.ρ x*√(√(stress2 a₀.u a₀.p x))) P := by
  have i : Continuous (fun x => a₀.ρ x*√(√(stress2 a₀.u a₀.p x))) :=
    a₀.cr.mul (((((a₀.cu.pow 2).div_const _).pow 2).add (a₀.cp.pow 2)).sqrt.sqrt)
  have j : Function.Periodic (fun x => a₀.ρ x*√(√(stress2 a₀.u a₀.p x))) P :=
    fun x => by simp only [stress2,bend,a₀.pr x,a₀.pu x,a₀.pp x]
  rw [←a₀.density.pull_total ξ i j]
  unfold Axis.integral
  congr 1
  funext y
  simp only [axis,Axis.root,Axis.square,Sample.arcSpeed,Density.pull,stress2,bend]
  ring
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

theorem Cohort.physical (z₁ : Cohort ps c) (n) (l : s∈unitSeg) :
    ∃ w z : Axis (limitSize c M) (scale (k₁ n)) ((ps n).mass s),
    w.Aligned z ∧
    Slice (ps n) _ _ ((ps n).phys s) (z₁.X first n s) (z₁.U first n s) (z₁.W first n s) w ∧
    Slice (ps n) _ _ ((ps n).phys s) (z₁.X second n s) (z₁.U second n s) (z₁.W second n s) z ∧
    w.integral=actual (ps n) s := by
  have i := (ps n).within l
  have e : (dataAt (ps n) ((ps n).phys s)).density.mass=(ps n).mass s := regularized _ i.1
  rw [←e]
  exact ⟨_,_,agree _ _ _ _ _,slice (z₁.smooth n) (z₁.base n) (z₁.small n) first i,
    slice (z₁.smooth n) (z₁.base n) (z₁.small n) second i,sample_phase _ _ _⟩

end

/-! ## Removing the stress weight by a continuous test -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average

def trimPower (d r : ℝ) := 1/(r^5+d^5)
theorem trim_error (p : 0≤r) (e : 0<d) :
    0≤r-trimPower d r*r^6 ∧ r-trimPower d r*r^6≤d := by
  have a : 0<r^5+d^5 := by positivity
  rw [show r-trimPower d r*r^6=r*d^5/(r^5+d^5) by unfold trimPower;field_simp;ring]
  refine ⟨by positivity,(div_le_iff₀ a).mpr ?_⟩
  rcases le_total r d with i|i
  · exact (mul_le_mul_of_nonneg_right i (by positivity : 0≤d^5)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) e.le)
  have h := pow_le_pow_left₀ e.le i 4
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg p e.le),pow_pos e 6]

theorem taper {r₀ : ℕ → ℝ → ℝ} (p : 0<d) (t : Slow r₀ f)
    (h : ∀ n x,0≤r₀ n x) (g : ∀ x,0≤f x) :
    Slow (fun n x => trimPower d (r₀ n x)) (fun x => trimPower d (f x)) :=
  (fixed (continuous_const (y:=(1:ℝ)))).div
    ((t.pow 5).add (fixed (continuous_const (y:=d^5))))
    (fun n x => by have := h n x;positivity) (fun x => by have := g x;positivity)

theorem Axis.trim (w : Axis K ε m) (p : 0<d) :
    |mean*w.integral-pair (fun x => trimPower d (w.root x))
      (fun x => mean*w.weightedDensity x)|≤mean*d*K := by
  let h (x) := trimPower d (w.root x)
  have z := cycle.mean_pos
  have l : Continuous h := continuous_const.div ((w.cr.pow 5).add continuous_const)
    (fun x => by have := w.root_nn x;positivity)
  have a : Continuous w.weightedDensity := w.cg.mul (w.cr.pow 6)
  let f (x) := mean*(w.g x*w.root x)-h x*(mean*w.weightedDensity x)
  have b : Continuous f := (continuous_const.mul (w.cg.mul w.cr)).sub
    (l.mul (continuous_const.mul a))
  have g (x) : |f x|≤mean*d*w.g x := by
    obtain ⟨r,u⟩ := trim_error (w.root_nn x) p
    have c := mul_nonneg z.le (w.pg' x).le
    rw [show f x=mean*w.g x*(w.root x-trimPower d (w.root x)*w.root x^6)
      by unfold f h weightedDensity;ring,abs_of_nonneg (mul_nonneg c r)]
    exact (mul_le_mul_of_nonneg_left u c).trans_eq (by ring)
  have m := total_mon b.abs (g:=fun x => mean*d*w.g x) (continuous_const.mul w.cg) g
  rw [total_scale] at m
  have t := (total_abs f).trans (m.trans (mul_le_mul_of_nonneg_left w.length (by positivity)))
  unfold f at t
  rw [total_diff (f:=fun x => mean*(w.g x*w.root x))
    (g:=fun x => h x*(mean*w.weightedDensity x))
    (continuous_const.mul (w.cg.mul w.cr)) (l.mul (continuous_const.mul a)),total_scale] at t
  exact t

end

/-! ## Convergence of the truncated phase at the limit -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average

theorem inv_int (c : Continuous l) (h : ∀ x,0≤l x)
    (t : (∫⁻ x,(ENNReal.ofReal (l x))⁻¹ ∂sliceVol)≤ENNReal.ofReal K) :
    Integrable (fun x => (l x)⁻¹) sliceVol := by
  refine ⟨c.measurable.inv.aestronglyMeasurable,?_⟩
  apply lt_of_le_of_lt _ (t.trans_lt ENNReal.ofReal_lt_top)
  apply lintegral_mono
  intro x
  dsimp only
  rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (h x))]
  exact ENNReal.ofReal_inv_le

theorem half_int (c : Continuous l) (h : ∀ x,0≤l x)
    (t : Integrable (fun x => (l x^2)⁻¹) sliceVol) :
    Integrable (fun x => (l x)⁻¹) sliceVol := by
  apply ((integrable_const (μ:=sliceVol) (1:ℝ)).add t).mono'
    c.measurable.inv.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,Pi.inv_apply,abs_of_nonneg (inv_nonneg.mpr (h x)),Pi.add_apply,←inv_pow]
    nlinarith only [sq_nonneg ((l x)⁻¹-1),sq_nonneg (l x)⁻¹]

theorem trim_target (c : Continuous l) (h : ∀ᵐ x ∂sliceVol,0<l x)
    (p : 0<m) (v : Integrable (fun x => (l x)⁻¹) sliceVol) :
    Tendsto (fun n : ℕ => pair (fun x => trimPower (1/((n:ℝ)+1)) (l x))
      (fun x => m*l x^4)) atTop (𝓝 (m*total (fun x => (l x)⁻¹))) := by
  unfold pair total
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [←integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (μ:=sliceVol)
    (fun x => m*(l x)⁻¹) _ (v.const_mul _)
  · intro n
    filter_upwards [h] with x i
    rw [Real.norm_eq_abs,trimPower,abs_of_pos (by positivity),one_div]
    have e := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
      (by positivity : 0<l x^5) (le_add_of_nonneg_right
        (by positivity : 0≤(1/((n:ℝ)+1))^5))) (by positivity : 0≤m*l x^4)
    rw [one_div] at e
    exact e.trans_eq (by field_simp)
  · filter_upwards [h] with x i
    have k := ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 5).const_add (l x^5))
    rw [zero_pow (by decide : 5≠0),add_zero] at k
    have r := (k.inv₀ (by positivity)).mul_const (m*l x^4)
    rw [show (l x^5)⁻¹*(m*l x^4)=m*(l x)⁻¹ by field_simp] at r
    simpa only [trimPower,one_div] using r
  · intro n
    unfold trimPower
    apply Measurable.aestronglyMeasurable
    fun_prop

end

/-! ## Recover the unweighted phase by sending the cutoff to zero -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average

theorem two_limits {f g h : ℕ → ℝ} {u : ℕ → ℕ → ℝ}
    (a : Tendsto g atTop (𝓝 x)) (b : Tendsto h atTop (𝓝 0))
    (c : ∀ k,Tendsto (u k) atTop (𝓝 (g k)))
    (d : ∀ k n,|f n-u k n|≤h k) : Tendsto f atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro δ i
  have r := b.add (a.dist (tendsto_const_nhds (x:=x)))
  rw [dist_self,add_zero] at r
  obtain ⟨k,e⟩ := (r.eventually (gt_mem_nhds (half_pos i))).exists
  filter_upwards [Metric.tendsto_nhds.mp (c k) _ (half_pos i)] with n j
  have u₀ : dist (f n) (u k n)≤h k := by rw [Real.dist_eq];exact d _ _
  linarith only [e,u₀,j,dist_triangle (f n) (u k n) x,dist_triangle (u k n) (g k) x]

theorem ModesLimit.phase (e : ModesLimit w m l) (p : 0<m) (h : ∀ x,0≤l x)
    (a : ∀ᵐ x ∂sliceVol,0<l x) (r : Integrable (fun x => (l x)⁻¹) sliceVol) :
    Tendsto (fun n => mean*(w n).integral) atTop (𝓝 (m*total (fun x => (l x)⁻¹))) := by
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul mean).mul_const K
  rw [mul_zero,zero_mul] at t
  refine two_limits (u:=fun k n => pair (fun x => trimPower (1/((k:ℝ)+1)) ((w n).root x))
    (fun x => mean*(w n).weightedDensity x)) (trim_target e.root.lim a p r) t ?_
    (fun k n => (w n).trim (by positivity))
  exact fun k => e.density.test (taper (by positivity) e.root (fun n => (w n).root_nn) h)

end

/-! ## Identification of the phase integral on regular slices -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}

def amplitude (P₁ P₂ : ℝ → ℝ) (x) := √(rad P₁ P₂ x)
def phaseValue (m : ℝ) (F₁ F₂ : ℝ → ℝ) := functional m (deriv F₁) (deriv F₂)
def phaseAt (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  phaseValue (μ s) (canon Y₁ s) (canon Y₂ s)

namespace Regular
variable (e : Regular m F₁ F₂ P₁ P₂)
include e

theorem radius_ct : Continuous (rad P₁ P₂) := ((e.cx.pow 2).add (e.cy.pow 2)).sqrt
theorem amp_pos : ∀ᵐ x ∂sliceVol,0<amplitude P₁ P₂ x :=
  e.nz.mono fun _ p => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr p)

theorem phase :
    phaseValue m F₁ F₂=m*total (fun x => (amplitude P₁ P₂ x)⁻¹) := by
  unfold phaseValue functional total
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [e.nz] with x i
  rw [e.norm x i,←mul_div_assoc,←pow_two,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq e.mass.le,
    div_eq_mul_inv]
  rfl
end Regular
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average
namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁

theorem inverse_square :
    Integrable (fun x => (rad (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) x)⁻¹) sliceVol :=
  inv_int v₁.regular.radius_ct (fun _ => Real.sqrt_nonneg _)
    (v₁.reciprocal v₁.convergence.1 v₁.convergence.2)

theorem inv_amp :
    Integrable (fun x => (amplitude (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) x)⁻¹) sliceVol := by
  apply half_int v₁.regular.radius_ct.sqrt (fun _ => Real.sqrt_nonneg _)
  have h (x) : 0≤rad (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) x := Real.sqrt_nonneg _
  simp_rw [Real.sq_sqrt (h _)]
  exact v₁.inverse_square
end Visit

end

/-! ## Actual phase convergence on every bounded-loss visit -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average
namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁

theorem modes (w : ∀ n,Axis (limitSize c M) (scale (k₁ n)) ((ps n).mass (σ n)))
    (a : ∀ n,(w n).cost≤D) (h : ∀ n,(w n).square=xsq z₁ σ n) :
    ModesLimit w (μ s) (amplitude (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s)) := by
  have k : Slow (atSlice (z₁.W first) σ) (fieldX μ Y₁ Y₂ s) := by
    refine ⟨fun n => ?_,v₁.convergence.1.ct,v₁.convergence.1.conv.tendstoUniformlyOn⟩
    obtain ⟨w,z,_,l,_⟩ := z₁.pair n (v₁.seq n)
    rw [atSlice,l.raw];exact w.craw
  have l : Slow (atSlice (z₁.W second) σ) (fieldY μ Y₁ Y₂ s) := by
    refine ⟨fun n => ?_,v₁.convergence.2.ct,v₁.convergence.2.conv.tendstoUniformlyOn⟩
    obtain ⟨w,z,_,_,l⟩ := z₁.pair n (v₁.seq n)
    rw [atSlice,l.raw];exact z.craw
  refine ⟨v₁.masses,?_,z₁.little,D,a⟩
  rw [show (fun n => (w n).root)=(fun n x => √(√(xsq z₁ σ n x))) by
    funext n x;rw [Axis.root,h n]]
  exact ((k.pow 2).add (l.pow 2)).sqrt.sqrt

theorem phase :
    Tendsto (fun n => mean*actual (ps n) (σ n)) atTop (𝓝 (phaseAt μ Y₁ Y₂ s)) := by
  choose w z r a b y using fun n => z₁.physical n (v₁.seq n)
  have d (n) := (a n).cost.ge.trans (v₁.loss n)
  have t (n) : (w n).square=xsq z₁ σ n := by
    funext x
    rw [xsq,(a n).raw,(b n).raw,(r n).square]
  rw [phaseAt,v₁.regular.phase]
  apply ((v₁.modes w d t).phase v₁.regular.mass (fun _ => Real.sqrt_nonneg _)
    v₁.regular.amp_pos v₁.inv_amp).congr'
  exact Eventually.of_forall fun n => congrArg (mean*·) (y n)

end Visit

theorem Limit.phase_ae (e : Limit z₁ τ μ Y₁ Y₂) :
    ∀ᵐ s ∂clockVol,0<deriv τ s →
      phaseAt μ Y₁ Y₂ s=μ s*total
        (fun x => (amplitude (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) x)⁻¹) := by
  filter_upwards [e.clocks.supported,ae_restrict_mem measurableSet_Ioc] with s q l
  exact fun h => (e.regular (Ioc_subset_Icc_self l) (q h)).phase

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cohort.physical
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.original_formula
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.trim
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.taper
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.trim_target
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.inv_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ModesLimit.phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Regular.phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.inverse_square
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.inv_amp
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.phase_ae
