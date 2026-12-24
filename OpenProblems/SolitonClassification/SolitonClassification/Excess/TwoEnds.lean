import SolitonClassification.Excess.AxialAverage
import SolitonClassification.Spiral.SharpRotation
import SolitonClassification.Limits.Momentum

/-! # Two signed offsets determine the pitch at a diameter crossing -/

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

variable {Y W U : ℕ → ℝ → ℂ} {τ : ℂ}

def stressVector (p : Vector4) := ((p 0^2/2:ℝ):ℂ)+(p 1:ℂ)*Complex.I

def loadVector (p : Vector4) := (p 3:ℂ)+(p 2:ℂ)*Complex.I

def layerStress (d : Layer) (t : ℝ) (U : ℂ) :=
  (d.d:ℂ)^2*stressVector (d.z t)*U

theorem stress_norm (p : Vector4) : ‖stressVector p‖=mag p := by
  rw [stressVector,Complex.norm_def,Complex.normSq_add_mul_I]
  rfl

theorem load_norm (p : Vector4) : ‖loadVector p‖^2=lengthSq p := by
  rw [loadVector,← Complex.normSq_eq_norm_sq,Complex.normSq_add_mul_I]
  exact add_comm _ _

theorem layer_norm (d : Layer) (t : ℝ) (h : ‖τ‖=1) :
    ‖layerStress d t τ‖=d.weight t := by
  rw [layerStress,norm_mul,norm_mul,norm_pow,h,mul_one,stress_norm,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  rfl

theorem drift_eq (p : Vector4) : drift p=(p 0^2/2)/root p := by
  by_cases i : root p=0
  · simp [drift,i]
  unfold drift shape
  field_simp

theorem test_identity (d : Layer) (t : ℝ) (h : ‖τ‖=1) :
    (layerStress d t τ / (√‖layerStress d t τ‖:ℝ) * conj τ).re =
      d.d*drift (d.z t) := by
  rw [layer_norm d t h,Layer.weight,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq d.dp.le,layerStress,div_mul_eq_mul_div,mul_assoc _ τ,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,mul_one,
    Complex.div_ofReal_re,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    drift_eq]
  have i : (stressVector (d.z t)).re=(d.z t 0)^2/2 := by simp [stressVector,pow_two]
  rw [i]
  change _/(d.d * root (d.z t))=_
  rw [div_mul_eq_div_div]
  have g := d.dp
  rw [show d.d^2*(d.z t 0^2/2)/d.d=d.d*(d.z t 0^2/2) by field_simp]
  ring

theorem momentum_limit {F : α → ℂ} {v : ℂ} (h : Tendsto F l (𝓝 v)) :
    Tendsto (fun n => F n/(√‖F n‖:ℝ)) l (𝓝 (v/(√‖v‖:ℝ))) := by
  by_cases i : v=0
  · subst v
    rw [zero_div,tendsto_zero_iff_norm_tendsto_zero]
    have a := h.norm.sqrt
    rw [norm_zero,Real.sqrt_zero] at a
    exact a.congr fun n => (momentum_norm (fun _ => F n) 0).symm
  exact h.div h.norm.sqrt.ofReal (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr i)).ne')

theorem projected_limit (i : 0≤a) :
    (-(a:ℂ))/(√‖-(a:ℂ)‖:ℝ) = -(√a:ℝ) := by
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i,neg_div]
  congr 1
  norm_cast
  simpa only [Real.mul_self_sqrt i] using mul_self_div_self (√a)

end

/-! ## The limiting work is read off from position and stress alone -/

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

variable {Y W U : ℕ → ℝ → ℂ} {τ : ℂ}

theorem axial_error (d : Layer) (t : ℝ) (h : ‖τ‖=1) :
    |d.d*drift (d.z t)+√(waveHeight t)*τ.re| ≤
      ‖layerStress d t τ/(√‖layerStress d t τ‖:ℝ)+(√(waveHeight t):ℝ)‖ := by
  rw [←test_identity d t h]
  have a := Complex.abs_re_le_norm
    ((layerStress d t τ/(√‖layerStress d t τ‖:ℝ)+(√(waveHeight t):ℝ))*conj τ)
  rw [norm_mul,RCLike.norm_conj,h,mul_one,add_mul,Complex.add_re,Complex.re_ofReal_mul,
    Complex.conj_re] at a
  exact a

/-- Position and stress are expressed in a frame whose positive real
direction is that of the initial radial segment. -/
structure Diameter (Z : ℕ → Layer) (T : ℝ) (Y U : ℕ → ℝ → ℂ) : Prop where
  stop : T<endTime
  rate : ∀ n t, HasDerivAt (Y n) (U n t) t
  unit : ∀ n t, ‖U n t‖=1
  position : ∀ t ∈ Icc 0 T, Tendsto (fun n => Y n.1 n.2) (focus t) (𝓝 ((1-γ*t:ℝ):ℂ))
  stress : ∀ t ∈ Icc 0 T,
    Tendsto (fun n => layerStress (Z n.1) n.2 (U n.1 n.2)) (focus t) (𝓝 (-(waveHeight t:ℂ)))

namespace Diameter
variable (e : Diameter Z T Y U)
include e

theorem sub (i : Tendsto φ atTop atTop) : Diameter (Z ∘ φ) T (Y ∘ φ) (U ∘ φ) :=
  by
    refine ⟨e.stop,fun n => e.rate (φ n),fun n => e.unit (φ n),?_,?_⟩
    · intro t j
      have h := (e.position t j).comp ((i.comp tendsto_fst).prodMk tendsto_snd)
      exact h
    · intro t j
      have h := (e.stress t j).comp ((i.comp tendsto_fst).prodMk tendsto_snd)
      simp only [Function.comp_def] at h ⊢
      exact h

theorem projection :
    Projection Z T (fun n t => (Y n t).re) (fun n t => (U n t).re) := by
  refine ⟨e.stop,fun n t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (e.rate n t),
    fun n t => (Complex.abs_re_le_norm _).trans_eq (e.unit n t),
    fun t i => (Complex.continuous_re.tendsto _).comp (e.position t i),?_⟩
  intro t i
  have a := (momentum_limit (e.stress t i)).add
    ((Ray.height_cont.sqrt.tendsto _).comp tendsto_snd).ofReal
  rw [projected_limit (Ray.height_nn ⟨i.1,i.2.trans e.stop.le⟩),neg_add_cancel] at a
  have h := a.norm
  rw [norm_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun n => abs_nonneg _)
    (fun n => axial_error (Z n.1) n.2 (e.unit _ _)) h

theorem average (v : 0<T) (j : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (Z n).work (f n) T) atTop (𝓝 (primitive T)) :=
  e.projection.work_limit v j
end Diameter

end

/-! ## A one-sided relation between true displacement and pitch without a pitch-scale bound -/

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

variable {Y W U : ℕ → ℝ → ℂ} {τ : ℂ}

/-- The same signed coefficient appears in both the iterated and
macroscopic limits. No prior bound on angular speed divided by d. -/
def kick (d : Layer) (t : ℝ) := impact (d.z t)
def spin (d : Layer) := d.b/d.d

structure Reading (Z : ℕ → Layer) (T σ : ℝ) (u : ℕ → ℝ) : Prop where
  sq : σ^2=1
  average : Tendsto u atTop (𝓝 (primitive T))
  limit : Tendsto (fun n => kick (Z n) T-spin (Z n)*u n) atTop (𝓝 (σ*Cf))

theorem Reading.sub (e : Reading Z T σ u) (i : Tendsto φ atTop atTop) :
    Reading (Z ∘ φ) T σ (u ∘ φ) := by
  refine ⟨e.sq,e.average.comp i,?_⟩
  have d := e.limit.comp i
  exact d

theorem Track.reading (e : Track Z S T f p) (g : Signed σ p) (k : Diameter Z T Y U) :
    Reading Z T σ (fun n => (Z n).work (f n) T) := by
  refine ⟨g.sq,k.average e.pass.time e.center,?_⟩
  apply (e.outgoing g).congr'
  filter_upwards [e.small_pitch] with n a
  unfold kick spin
  rw [Layer.identity (Z n) a.1 (f n) T,add_sub_cancel_right]

structure HalfWave (Z : ℕ → Layer) (T : ℝ) : Prop where
  radial : ∃ S, Passage Z S T
  axial : ∃ Y U, Diameter Z T Y U

theorem HalfWave.sub (g : HalfWave Z T) (i : Tendsto φ atTop atTop) :
    HalfWave (Z ∘ φ) T := by
  obtain ⟨S,k⟩ := g.radial
  obtain ⟨Y,U,l⟩ := g.axial
  exact ⟨⟨S,k.sub i⟩,⟨_,_,l.sub i⟩⟩

theorem HalfWave.read (g : HalfWave Z T) :
    ∃ φ, StrictMono φ ∧ ∃ σ u, Reading (Z ∘ φ) T σ u := by
  obtain ⟨S,k⟩ := g.radial
  obtain ⟨Y,U,l⟩ := g.axial
  obtain ⟨φ,h,f,p,j⟩ := k.marked
  obtain ⟨σ,e⟩ := j.sign
  have t : Track (Z ∘ φ) S T f p := ⟨j,k.sub h.tendsto_atTop⟩
  exact ⟨φ,h,σ,_,t.reading e (l.sub h.tendsto_atTop)⟩

theorem Reading.displacement (e : Reading Z T σ u)
    (i : Tendsto (fun n => spin (Z n)) atTop (𝓝 a)) :
    Tendsto (fun n => kick (Z n) T) atTop (𝓝 (σ*Cf+a*primitive T)) := by
  simpa only [Pi.mul_def,sub_add_cancel] using e.limit.add (i.mul e.average)

end

/-! ## Eliminating the two unknown endpoint displacements -/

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

variable {Y W U : ℕ → ℝ → ℂ} {τ : ℂ}

variable {Z' : ℕ → Layer} {σ' : ℝ}

structure Opposed (Z Z' : ℕ → Layer) (T : ℝ) : Prop where
  same : ∀ n, spin (Z' n)=spin (Z n)
  reverse : ∀ n, kick (Z' n) T= -kick (Z n) T

theorem Opposed.sub (h : Opposed Z Z' T) (φ : ℕ → ℕ) :
    Opposed (Z ∘ φ) (Z' ∘ φ) T :=
  ⟨fun n => h.same (φ n),fun n => h.reverse (φ n)⟩

theorem Reading.solve (w : Reading Z T σ u) (w' : Reading Z' T σ' y)
    (h : Opposed Z Z' T) (i : 0<primitive T) :
    Tendsto (fun n => spin (Z n)) atTop (𝓝 (-((σ+σ')/2)*Cf/primitive T)) := by
  have k := w.average.add w'.average
  have j : 0<primitive T+primitive T := by positivity
  have z := (w.limit.add w'.limit).neg.div k j.ne'
  rw [show -(σ*Cf+σ'*Cf)/(primitive T+primitive T) =
    -((σ+σ')/2)*Cf/primitive T by rw [←two_mul];ring] at z
  apply z.congr'
  filter_upwards [k.eventually_const_lt j] with n l
  rw [Pi.div_apply,h.same,h.reverse,div_eq_iff l.ne']
  ring

theorem Reading.matching (w : Reading Z T σ u) (w' : Reading Z' T σ' y)
    (h : Opposed Z Z' T) (i : 0<primitive T) :
    Tendsto (fun n => spin (Z n)*primitive T) atTop (𝓝 (-((σ+σ')/2)*Cf)) ∧
    Tendsto (fun n => kick (Z n) T) atTop (𝓝 ((σ-σ')/2*Cf)) := by
  have v := w.solve w' h i
  constructor
  · simpa only [div_mul_cancel₀ _ i.ne'] using v.mul_const (primitive T)
  have b := w.displacement v
  rw [div_mul_cancel₀ _ i.ne',show σ*Cf+ -((σ+σ')/2)*Cf=(σ-σ')/2*Cf by ring] at b
  exact b

def centreMass := π/(4*√(3*γ))

theorem centreMass_pos : 0<centreMass := by
  have := γ_pos
  unfold centreMass
  positivity

structure Balance (Z : ℕ → Layer) (σ σ' : ℝ) : Prop where
  left : σ^2=1
  right : σ'^2=1
  pitch : Tendsto (fun n => spin (Z n)*centreMass) atTop (𝓝 (-((σ+σ')/2)*Cf))
  offset : Tendsto (fun n => kick (Z n) Ray.center) atTop (𝓝 ((σ-σ')/2*Cf))

/-- The two center readings force both limits, without an a priori
bound on the size of the scaled pitch. -/
theorem two_ends (l : HalfWave Z Ray.center) (r : HalfWave Z' Ray.center)
    (h : Opposed Z Z' Ray.center) :
    ∃ φ, StrictMono φ ∧ ∃ σ σ', Balance (Z ∘ φ) σ σ' := by
  obtain ⟨φ,i,σ,u,k⟩ := l.read
  obtain ⟨ψ,j,σ',y,w⟩ := (r.sub i.tendsto_atTop).read
  have a : primitive Ray.center=centreMass := center_primitive
  have b := (k.sub j.tendsto_atTop).matching w ((h.sub φ).sub ψ) (by rw [a];exact centreMass_pos)
  rw [a] at b
  exact ⟨φ ∘ ψ,i.comp j,σ,σ',k.sq,w.sq,b.1,b.2⟩

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.test_identity
#print axioms ClosedSimilarity.Limits.Excess.momentum_limit
#print axioms ClosedSimilarity.Limits.Excess.Diameter.average
#print axioms ClosedSimilarity.Limits.Excess.HalfWave.read
#print axioms ClosedSimilarity.Limits.Excess.Reading.displacement
#print axioms ClosedSimilarity.Limits.Excess.Reading.solve
#print axioms ClosedSimilarity.Limits.Excess.Reading.matching
#print axioms ClosedSimilarity.Limits.Excess.two_ends
