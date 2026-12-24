import SolitonClassification.Excess.WaveEstimates

/-! # Propagation of the signed scattering limit -/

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

def Control (l : Layer) (T s t : ℝ) : Prop :=
  Band (cover T) l.rate l.pitch (l.z t) ∧ l.lag s t ≤ factor T*mag (l.z t)

structure Track (Z : ℕ → Layer) (S T : ℝ) (f : ℕ → ℝ) (p : Vector4) : Prop
    extends Marked Z S f p where
  pass : Passage Z S T

namespace Track
variable (e : Track Z S T f p)
include e

theorem sub (i : Tendsto φ atTop atTop) : Track (Z ∘ φ) S T (f ∘ φ) p :=
  ⟨e.toMarked.sub i,e.pass.sub i⟩

theorem near (j : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (f n) (y n),
      Zone (cover T) (Z n).rate (Z n).pitch ((Z n).z t) := by
  apply on_intervals e.center j
  intro φ i t v u _ k
  rw [Icc_self,mem_singleton_iff] at v
  subst t
  exact (e.pass.sub i).zone k

theorem start (M C : ℝ) (b : Signed σ p) :
    ∃ s>0, ∀ᶠ n in atTop,
      gate M C+2*C < drop ((Z n).zoom (f n) s) := by
  obtain ⟨s,i,j⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (b.growth.eventually (eventually_gt_atTop (gate M C+2*C)))).exists
  exact ⟨s,i,((drop_c.tendsto _).comp (e.value s)).eventually_const_lt j⟩

theorem near_control (k : Budget (cover T) C) (r : 0<s)
    (u : ∀ᶠ n in atTop, gate (cover T) C+2*C < drop ((Z n).zoom (f n) s))
    (j : Tendsto y atTop (𝓝 0)) (v : ∀ n, f n+(Z n).d^2*(2*s) ≤ y n) :
    ∀ᶠ n in atTop, Control (Z n) T (f n) (y n) := by
  filter_upwards [e.near j,u,e.small_pitch] with n h w g
  let x := (Z n).lag (f n) (y n)
  have a : 2*s≤x := by
    rw [show x=(y n-f n)/(Z n).d^2 from rfl,le_div_iff₀ (Z n).pos_sq]
    linarith only [v n]
  have m : ∀ t ∈ Icc s x, Zone (cover T) (Z n).rate (Z n).pitch
      ((Z n).zoom (f n) t) := by
    intro t ht
    apply h (f n+(Z n).d^2*t)
    have l := mul_le_mul_of_nonneg_left ht.2 (Z n).pos_sq.le
    have c : f n + (Z n).d^2*x = y n := (Z n).exact_time _ _
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Z n).pos_sq.le (r.le.trans ht.1)),
      by linarith only [l,c]⟩
  have d := k.scale ((Z n).flow g.1 (f n)) m w (right_mem_Icc.mpr (by linarith only [a,r])) a
  unfold x at d
  rw [Layer.zoom_lag] at d
  exact ⟨d.1,d.2.trans (mul_le_mul_of_nonneg_right e.pass.factor_big.le (mag0 _))⟩

theorem covered (k : Budget (cover T) C) (b : Signed σ p) :
    ∃ v>0, ∀ᶠ n in atTop, ∀ x ∈ Icc v ((Z n).lag (f n) T),
      Band (cover T) (Z n).rate (Z n).pitch ((Z n).zoom (f n) x) ∧
      x ≤ factor T*mag ((Z n).zoom (f n) x) := by
  obtain ⟨s,r,u⟩ := e.start _ _ b
  have l : ∀ᶠ n in atTop, ∀ t ∈ Icc (f n+(Z n).d^2*(2*s)) T,
      Control (Z n) T (f n) t := by
    apply on_intervals (e.early _) tendsto_const_nhds
    intro φ i t it y hy j
    rcases it.1.eq_or_lt with h|h
    · subst t
      exact (e.sub i).near_control k r (i.eventually u) j (fun n => (hy n).1)
    exact (e.pass.sub i).middle ⟨h,it.2⟩ j (e.center.comp i)
  refine ⟨2*s,by positivity,?_⟩
  filter_upwards [l] with n q
  intro x hx
  have d := (Z n).pos_sq.le
  have a := add_le_add_right (mul_le_mul_of_nonneg_left hx.1 d) (f n)
  have c := add_le_add_right (mul_le_mul_of_nonneg_left hx.2 d) (f n)
  rw [Layer.exact_time] at c
  have z := q _ ⟨a,c⟩
  unfold Control at z
  rw [Layer.lag_time] at z
  exact z

end Track

end

/-! ## The corrected displacement at any interior observation time -/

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

def remainder (d : Layer) (s x : ℝ) :=
  Frame.residual d.rate d.pitch (d.zoom s) x

namespace Track
variable (e : Track Z S T f p)
include e

theorem finite_flux (s : ℝ) :
    Tendsto (fun n => Frame.flux ((Z n).zoom (f n)) s) atTop
      (𝓝 (Frame.flux (ice p) s)) := by
  have t := e.fade_a.prodMk_nhds (e.fade_b.prodMk_nhds e.seed)
  apply (((reference_c s).tendsto _).comp t).congr
  intro n
  have h : (Z n).zoom (f n) = travel ((Z n).d^2*(Z n).a)
      ((Z n).d^2*(Z n).b) ((Z n).z (f n)) :=
    unique ((Z n).ode _) (Layer.zoom_zero _ _)
  exact congrArg (fun z => Frame.flux z s) h.symm

theorem finite_residual (g : Signed σ p) (s : ℝ) (h : 0≤s) :
    Tendsto (fun n => remainder (Z n) (f n) s) atTop (𝓝 (impact (ice p s))) := by
  have a := (impact_c (g.pos h)).tendsto.comp (e.value s)
  have b := (e.fade_a.mul e.speed).mul (e.finite_flux s)
  rw [zero_mul,zero_mul] at b
  simpa only [sub_zero,Function.comp_def,Pi.mul_def,Layer.rate,remainder,Frame.residual] using a.sub b

theorem at_fast_times (g : Signed σ p) (l : Tendsto y atTop atTop)
    (j : ∀ᶠ n in atTop, y n ≤ (Z n).lag (f n) T) :
    Tendsto (fun n => remainder (Z n) (f n) (y n)) atTop (𝓝 (σ*Cf)) := by
  obtain ⟨C,k⟩ := budgets (M:=cover T) (by linarith only [e.pass.cover_large])
  obtain ⟨v,r,w⟩ := e.covered k g
  rw [Metric.tendsto_nhds]
  intro ε a
  have b : 0<ε/3 := by positivity
  obtain ⟨s,u,h,c⟩ := ((eventually_gt_atTop v).and
    ((((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop
      (C*(factor T^2+2*factor T))).eventually_lt_const b).and
      (Metric.tendsto_nhds.mp g.offset _ b))).exists
  have m := r.trans u
  filter_upwards [w,j,l.eventually (eventually_ge_atTop s),e.small_pitch,
    Metric.tendsto_nhds.mp (e.finite_residual g s m.le) _ b] with n z i t q h₁
  have pt : dist (remainder (Z n) (f n) (y n)) (remainder (Z n) (f n) s) < ε/3 := by
    rw [Real.dist_eq]
    exact (k.tail e.pass.factor_pos ((Z n).flow q.1 (f n)) m t
      (fun x ix => z x ⟨u.le.trans ix.1,ix.2.trans i⟩)).trans_lt h
  exact lt_of_le_of_lt (dist_triangle _ (remainder (Z n) (f n) s) _) (by
    linarith only [pt,(dist_triangle (remainder (Z n) (f n) s)
      (impact (ice p s)) (σ*Cf)),h₁,c])

theorem outgoing (g : Signed σ p) :
    Tendsto (fun n => remainder (Z n) (f n) ((Z n).lag (f n) T)) atTop
      (𝓝 (σ*Cf)) := e.at_fast_times g (e.lag_infinite e.center e.pass.time)
        (Eventually.of_forall fun _ => le_rfl)

end Track

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Track.covered
#print axioms ClosedSimilarity.Limits.Excess.Track.outgoing
#print axioms ClosedSimilarity.Limits.Excess.Track.at_fast_times
