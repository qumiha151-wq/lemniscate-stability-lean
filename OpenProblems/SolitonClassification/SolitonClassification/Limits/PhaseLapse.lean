import SolitonClassification.Limits.BodyChart

/-! # The phase denominator tends to one even with arbitrary drifting sample points -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

def wave (z : State) := fast (coord z).1 (coord z).2
def denominator (ε θ : ℝ) (z : State) := Phased.W z+ε*atPhase (wave z) θ
def localState (ε θ : ℝ) (z : State) : Body :=
  (coord z,Phased.W z,(denominator ε θ z)⁻¹)
def track (r ε : ℝ) (f : ℝ → State) (x : ℝ) := localState ε (r*x) (f x)

theorem wave_smooth {z : State} (h : 0<Phased.W z) : ContDiffAt ℝ ω wave z := by
  have a := coord_smooth h
  exact (show ContDiff ℝ ω (fun v : ℝ × ℝ => fast v.1 v.2) by
    unfold fast L;fun_prop).contDiffAt.comp z a

theorem state_c {r ε : ℝ} {f : ℝ → State} (p : Continuous f)
    (a : ∀ x, 0<Phased.W (f x)) (b : ∀ x, 0<denominator ε (r*x) (f x)) :
    Continuous (track r ε f) := by
  have i : Continuous (coord ∘ f) := continuous_iff_continuousAt.mpr fun s =>
    (coord_smooth (a s)).continuousAt.comp (p.continuousAt)
  have j : Continuous (wave ∘ f) := continuous_iff_continuousAt.mpr fun s =>
    (wave_smooth (a s)).continuousAt.comp (p.continuousAt)
  have k : Continuous (Phased.W ∘ f) := p.snd.snd.fst
  exact i.prodMk (k.prodMk ((k.add ((scan_c r j).const_mul ε)).inv₀ fun t => (b t).ne'))

variable {ι : Type} {l : Filter ι} {f : ι → State} {e : ι → ℝ} {q : ℝ}

theorem height_limit (i : Tendsto f l (𝓝 (circle q))) :
    Tendsto (fun n => Phased.W (f n)) l (𝓝 1) := (continuous_snd.snd.fst.tendsto (circle q)).comp i

theorem denominator_limit (d : Tendsto e l (𝓝 0))
    (i : Tendsto f l (𝓝 (circle q))) (θ : ι → ℝ) :
    Tendsto (fun n => denominator (e n) (θ n) (f n)) l (𝓝 1) := by
  have k := ((wave_smooth (z:=circle q) zero_lt_one).continuousAt.tendsto).comp i
  simpa only [add_zero] using! (height_limit i).add (Averaging.shifted_sample d k θ)

theorem state_limit (d : Tendsto e l (𝓝 0))
    (i : Tendsto f l (𝓝 (circle q))) (θ : ι → ℝ) :
    Tendsto (fun n => localState (e n) (θ n) (f n)) l (𝓝 (rest q)) := by
  have k := ((coord_smooth (z:=circle q) zero_lt_one).continuousAt.tendsto).comp i
  rw [coord_at] at k
  have u := (denominator_limit d i θ).inv₀ one_ne_zero
  rw [inv_one] at u
  exact k.prodMk_nhds ((height_limit i).prodMk_nhds u)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.wave_smooth
#print axioms ClosedSimilarity.Limits.Selected.Response.state_c
#print axioms ClosedSimilarity.Limits.Selected.Response.denominator_limit
#print axioms ClosedSimilarity.Limits.Selected.Response.state_limit
