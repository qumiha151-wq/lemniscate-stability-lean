import SolitonClassification.Excess.IncomingTransfer
import SolitonClassification.Spiral.TransverseDrift
import SolitonClassification.Limits.ArcCorrector

/-! # A regularized position test for the transverse integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

open Ray (waveHeight endTime)
variable {T M C H : ℝ}

namespace Layer
variable (l : Layer)

def work (s t : ℝ) := l.d^3*Frame.flux (l.zoom s) (l.lag s t)

@[simp] theorem work_self (s : ℝ) : l.work s s=0 := by
  simp [work,lag,Frame.flux]

theorem work_d (s t : ℝ) : HasDerivAt (l.work s) (l.d*drift (l.z t)) t := by
  have k := (((hasDerivAt_id' t).sub_const s).div_const (l.d^2))
  have h : HasDerivAt (l.lag s) (1/l.d^2) t := k
  apply (((Frame.flux_d (l.ode s) _).comp t h).const_mul (l.d^3)).congr_deriv
  change l.d^3*(drift (l.zoom s (l.lag s t))*(1/l.d^2))=_
  rw [l.zoom_lag]
  have := l.dp
  field_simp

theorem identity (h : l.a≠0) (s t : ℝ) :
    impact (l.z t)=remainder l s (l.lag s t)+(l.b/l.d)*l.work s t := by
  unfold remainder Frame.residual work
  rw [l.pitch_eq h,l.zoom_lag]
  have := l.dp
  field_simp
  ring

end Layer

def smooth (ε t : ℝ) := √(waveHeight t+ε^2)
def gradient (ε t : ℝ) := ((2-2*γ*t)/3)/(2*smooth ε t)

theorem primitive_rate (t : ℝ) :
    HasDerivAt primitive (γ*√(waveHeight t)) t := by
  apply (((Ray.mass_d t).const_mul γ).const_mul (√2)).congr_deriv
  rw [Ray.density,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have e := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  linear_combination γ*√(waveHeight t)/2*e

theorem smooth_c (ε : ℝ) : Continuous (smooth ε) :=
  (Ray.height_cont.add continuous_const).sqrt

theorem smooth_d (p : 0<waveHeight t+ε^2) :
    HasDerivAt (smooth ε) (gradient ε t) t := by
  have h : HasDerivAt waveHeight ((2-2*γ*t)/3) t := by
    apply (((hasDerivAt_const_mul 2).sub (((hasDerivAt_id' t).pow 2).const_mul γ)
      ).div_const 3).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
  exact (h.add_const _).sqrt p.ne'

theorem smooth_error (i : 0≤waveHeight t) (u : 0<ε) :
    |smooth ε t-√(waveHeight t)|<2*ε := by
  have a := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) :
      waveHeight t ≤ waveHeight t+ε^2)
  have b := Real.sqrt_nonneg (waveHeight t)
  rw [smooth,abs_of_nonneg (sub_nonneg.mpr a),sub_lt_iff_lt_add,Real.sqrt_lt' (by positivity)]
  nlinarith only [Real.sq_sqrt i,mul_nonneg u.le b,sq_pos_of_pos u]

end

/-! ## Testing the drift using the axial position in place of an oscillator clock -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

open Ray (waveHeight endTime)
variable {T M C H : ℝ}

variable {X V : ℕ → ℝ → ℝ}

/-- X is a scalar position projection, V its derivative. Only the stress
weighted difference from the longitudinal direction needs to tend to zero. -/
structure Projection (Z : ℕ → Layer) (T : ℝ) (X V : ℕ → ℝ → ℝ) : Prop where
  stop : T<endTime
  rate : ∀ n t, HasDerivAt (X n) (V n t) t
  speed : ∀ n t, |V n t|≤1
  position : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n.1 n.2) (focus t) (𝓝 (1-γ*t))
  error : ∀ t ∈ Icc 0 T, Tendsto
    (fun n => (Z n.1).d*drift ((Z n.1).z n.2)+√(waveHeight n.2)*V n.1 n.2) (focus t) (𝓝 0)

def trial (d : Layer) (X : ℝ → ℝ) (ε s t : ℝ) :=
  d.work s t - primitive t + smooth ε t*(X t-(1-γ*t))

def testRate (d : Layer) (X V : ℝ → ℝ) (ε t : ℝ) :=
  d.d*drift (d.z t) + √(waveHeight t)*V t +
    gradient ε t*(X t-(1-γ*t)) + (smooth ε t-√(waveHeight t))*(V t+γ)

theorem trial_d {X V : ℝ → ℝ} (e : ∀ t, HasDerivAt X (V t) t) (d : Layer) (s : ℝ)
    (i : 0<waveHeight t+ε^2) :
    HasDerivAt (trial d X ε s) (testRate d X V ε t) t := by
  apply (((d.work_d s t).sub (primitive_rate t)).add
    ((smooth_d i).mul ((e t).sub ((hasDerivAt_const_mul γ).const_sub 1)))).congr_deriv
  simp only [Pi.sub_apply,testRate]
  ring

def tolerance (ε : ℝ) := ε*(4+2*γ)
theorem tolerance_pos (u : 0<ε) : 0<tolerance ε :=
  mul_pos u (by linarith only [γ_pos])

namespace Projection
variable (h : Projection Z T X V)
include h

theorem sub (i : Tendsto φ atTop atTop) : Projection (Z ∘ φ) T (X ∘ φ) (V ∘ φ) :=
  ⟨h.stop,fun n => h.rate (φ n),fun n => h.speed (φ n),
   fun t j => (h.position t j).comp ((i.comp tendsto_fst).prodMk tendsto_snd),
   fun t j => (h.error t j).comp ((i.comp tendsto_fst).prodMk tendsto_snd)⟩

theorem gradient_error (u : 0<ε) (j : t∈Icc 0 T) (l : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => gradient ε (y n)*(X n (y n)-(1-γ*y n))) atTop (𝓝 0) := by
  have v := Ray.height_nn ⟨j.1,j.2.trans h.stop.le⟩
  have w : 0<smooth ε t := Real.sqrt_pos.mpr (by positivity)
  have b : ContinuousAt (gradient ε) t :=
    (show Continuous (fun t => (2-2*γ*t)/3) by fun_prop).continuousAt.div
      ((smooth_c ε).const_mul 2).continuousAt (by positivity)
  have f := ((h.position t j).comp (tendsto_id.prodMk l)).sub ((l.const_mul γ).const_sub 1)
  rw [sub_self] at f
  have r := (b.tendsto.comp l).mul f
  rw [mul_zero] at r
  exact r

theorem test (u : 0<ε) (j : t∈Icc 0 T) (l : Tendsto y atTop (𝓝 t)) :
    ∀ᶠ n in atTop, 0<waveHeight (y n)+ε^2 ∧
      |testRate (Z n) (X n) (V n) ε (y n)| ≤ tolerance ε := by
  have v := Ray.height_nn ⟨j.1,j.2.trans h.stop.le⟩
  have m := ((Ray.height_cont.tendsto _).comp l).add_const (ε^2)
  have b := (((smooth_c ε).tendsto _).comp l).sub ((Ray.height_cont.sqrt.tendsto _).comp l)
  have r := ((h.error _ j).comp (tendsto_id.prodMk l)).add (h.gradient_error u j l)
  rw [add_zero] at r
  filter_upwards [m.eventually_const_lt (by positivity : 0<waveHeight t+ε^2),
    b.abs.eventually_lt_const (smooth_error v u),Metric.tendsto_nhds.mp r ε u]
      with n a i k
  have x : |V n (y n)+γ|≤1+γ := by
    simpa only [abs_of_pos γ_pos] using
      (abs_add_le _ _).trans (add_le_add_left (h.speed n (y n)) |γ|)
  rw [Real.dist_eq,sub_zero] at k
  refine ⟨a,(abs_add_le _ _).trans (le_trans (b:=ε+2*ε*(1+γ)) (add_le_add k.le ?_) ?_)⟩
  · rw [abs_mul]
    exact mul_le_mul i.le x (abs_nonneg _) (by positivity)
  · unfold tolerance
    linarith only [u]

end Projection

end

/-! ## Convergence of the full weighted integral via regularized axial projections -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

open Ray (waveHeight endTime)
variable {T M C H : ℝ}

variable {X V : ℕ → ℝ → ℝ}

namespace Projection
variable (h : Projection Z T X V)
include h

theorem control (j : Tendsto f atTop (𝓝 0)) (u : 0<ε) (v : 0<T) :
    ∀ᶠ n in atTop, |trial (Z n) (X n) ε (f n) T-trial (Z n) (X n) ε (f n) (f n)| ≤
      tolerance ε*(T-f n) := by
  have a : ∀ᶠ n in atTop, ∀ t ∈ Icc (f n) T, 0<waveHeight t+ε^2 ∧
      |testRate (Z n) (X n) (V n) ε t| ≤ tolerance ε := by
    apply on_intervals j tendsto_const_nhds
    intro φ i t m y _ d
    exact (h.sub i).test u m d
  filter_upwards [a,j.eventually_lt_const v] with n p g
  exact derivative_increment g.le fun t i => ⟨_,trial_d (h.rate n) _ _ (p t i).1,(p t i).2⟩

theorem remove (j : Tendsto f atTop (𝓝 t)) (v : t ∈ Icc 0 T) (ε : ℝ) :
    Tendsto (fun n => smooth ε (f n)*(X n (f n)-(1-γ*f n))) atTop (𝓝 0) := by
  have r := ((h.position t v).comp (tendsto_id.prodMk j)).sub ((j.const_mul γ).const_sub 1)
  have q := (((smooth_c ε).tendsto _).comp j).mul r
  rw [sub_self,mul_zero] at q
  exact q

theorem work_limit (v : 0<T) (j : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (Z n).work (f n) T) atTop (𝓝 (primitive T)) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  let ε := δ/(4*(4+2*γ)*(T+1))
  have r : 0<ε := by have := γ_pos;unfold ε;positivity
  have a := h.control j r v
  have b := h.remove j (left_mem_Icc.mpr v.le) ε
  have c := h.remove (f:=fun _ => T) tendsto_const_nhds (right_mem_Icc.mpr v.le) ε
  have k : Tendsto (fun n => primitive (f n)) atTop (𝓝 0) := by
    have m := (primitive_rate 0).continuousAt.tendsto.comp j
    simpa [primitive,Function.comp_def] using m
  have y : tolerance ε*(T+1)=δ/4 := by
    have x : 0<4+2*γ := by linarith only [γ_pos]
    unfold tolerance ε
    field_simp
  have o : 0<δ/4 := by positivity
  filter_upwards [a,j.eventually_const_lt (by norm_num : (-1:ℝ)<0),
    Metric.tendsto_nhds.mp b _ o,Metric.tendsto_nhds.mp c _ o,
    Metric.tendsto_nhds.mp k _ o] with n m q x z l
  rw [Real.dist_eq,sub_zero] at x z l
  have p := m.trans ((mul_le_mul_of_nonneg_left
    (show T-f n≤T+1 by linarith only [q]) (tolerance_pos r).le).trans_eq y)
  simp only [trial,Layer.work_self,zero_sub] at p
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [abs_le.mp p,abs_lt.mp x,abs_lt.mp z,abs_lt.mp l]

end Projection

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Layer.work_d
#print axioms ClosedSimilarity.Limits.Excess.Layer.identity
#print axioms ClosedSimilarity.Limits.Excess.Projection.test
#print axioms ClosedSimilarity.Limits.Excess.Projection.work_limit
