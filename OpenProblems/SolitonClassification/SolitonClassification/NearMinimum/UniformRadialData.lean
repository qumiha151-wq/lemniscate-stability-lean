import SolitonClassification.NearMinimum.RadialScaling

/-! # Uniform convergence of the scaled support data on the full interior return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

theorem movement (p : Profile) (x s : ℝ) : ‖p.X (x+s)-p.X x‖ ≤ |s| := by
  have b : ‖p.X (x+s)-p.X x‖ ≤ 1*‖x+s-x‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=p.X) (f':=p.T) (fun u _ => (p.c.lowBendingCurve.curve_deriv u).hasDerivWithinAt)
      (fun u _ => (tangent_unit p u).le) (mem_univ x) (mem_univ _)
  rwa [add_sub_cancel_left,Real.norm_eq_abs,one_mul] at b

namespace Far
variable (g : Far P Y W y u e)
include g

theorem nearby (l : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (P n).X (base (y n) e (u n)+r n)/↑(1+u n:ℝ))
      atTop (𝓝 ((e:ℂ)*(-W 0))) := by
  have b : Tendsto (fun n => (P n).X (base (y n) e (u n)+r n)-(P n).X (base (y n) e (u n)))
      atTop (𝓝 0) := by
    have a := l.abs
    rw [abs_zero] at a
    exact squeeze_zero_norm (fun n => movement _ _ _) a
  have h := (b.mul (large g.grows).inv_tendsto_atTop.ofReal).add g.position
  rw [zero_mul,zero_add] at h
  exact h.congr fun n => by simp only [Pi.inv_apply,Complex.ofReal_inv];ring

theorem load_limit (l : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => loadVector (rescale (e*shrink (u n))
      (jet (P n) (base (y n) e (u n)+r n)))) atTop (𝓝 1) := by
  have c := shifted_tangent g.center.small g.center.short g.zone l
  have h := ((g.center.test.gen.mul (g.nearby l)).mul
    ((Complex.continuous_conj.tendsto _).comp c)).const_mul (e:ℂ)
  have a : (e:ℂ)^2=1 := by exact_mod_cast g.sign
  rw [one_mul,mul_assoc _ (-W 0),Complex.mul_conj',norm_neg,g.center.short.peak,
    Complex.ofReal_one,one_pow,mul_one,←sq,a] at h
  refine h.congr' ?_
  filter_upwards [g.grows.eventually_ge_atTop 0] with n v
  rw [load_scale,←Complex.ofReal_pow,signed_cube g.sign v,physical_load,Complex.ofReal_div]
  simp only [Function.comp_def]
  ring

end Far
end Radial

end

/-! ## The full jet tends to the axial state at diverging radial distances -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

def lens (p : Profile) (x e s t : ℝ) :=
  rescale (e*shrink s) (jet p (base x e s+e*shrink s*t))

theorem lens_zero (p : Profile) (x e s : ℝ) : lens p x e s 0=scaled p x e s := by
  rw [lens,mul_zero,add_zero];rfl

theorem shifted_jet (p : Profile) (x : ℝ) :
    Solves (driven p.a p.b) (fun t => jet p (x+t)) := by
  intro t
  apply (((jet_solves p) _).scomp t ((hasDerivAt_id' t).const_add x)).congr_deriv
  rw [one_smul]

theorem lens_solves (p : Profile) (x e s : ℝ) :
    Solves (driven ((e*shrink s)^4*p.a) ((e*shrink s)^4*p.b)) (lens p x e s) :=
  rescale_ode (shifted_jet p _) _

namespace Far
variable (g : Far P Y W y u e)
include g

theorem axial (t : ℝ) :
    Tendsto (fun q => loadVector (lens (P q.1) (y q.1) e (u q.1) q.2))
      (focus t) (𝓝 1) := by
  unfold focus
  rw [tendsto_iff_seq_tendsto]
  intro b i
  have a := tendsto_fst.comp i
  have k := ((fade (g.grows.comp a)).const_mul e).mul (tendsto_snd.comp i)
  rw [mul_zero,zero_mul] at k
  exact (g.sub a).load_limit k

theorem jet_limit :
    Tendsto (fun n => scaled (P n) (y n) e (u n)) atTop (𝓝 Spiral.axis) := by
  have b := ((fade g.grows).const_mul e).pow 4
  rw [mul_zero,zero_pow (by decide : 4≠0)] at b
  have l := b.mul g.center.short.dil
  have m := b.mul g.center.short.vanish
  rw [zero_mul] at l m
  have h : StraightLoad (fun n => lens (P n) (y n) e (u n))
      (fun n => (e*shrink (u n))^4*(P n).a) (fun n => (e*shrink (u n))^4*(P n).b) 1 := by
    refine ⟨fun _ => lens_solves _ _ _ _,l,m,one_pos,?_,?_⟩
    · intro t
      have k := (Complex.continuous_im.tendsto _).comp (g.axial t)
      simp only [Function.comp_def,Complex.one_im,load_im] at k
      exact k
    intro t
    have k := (Complex.continuous_re.tendsto _).comp (g.axial t)
    simp only [Function.comp_def,Complex.one_re,load_re] at k
    exact k
  exact h.full.congr fun n => lens_zero _ _ _ _

end Far
end Radial

end

/-! ## Continuous rescaling through the physical center -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

theorem scale_continuous : Continuous (fun p : ℝ × Vector4 => rescale p.1 p.2) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [rescale] <;> fun_prop

theorem shrink_cont (l : 0≤s) : ContinuousAt shrink s := by
  have h : 0<1+s := by linarith
  exact ((continuousAt_id.const_add 1).rpow_const (Or.inl h.ne')).inv₀
    (Real.rpow_pos_of_pos h _).ne'

theorem reference_cont (l : 0≤s) : ContinuousAt reference s := by
  have h : 0<1+s := by linarith
  rw [continuousAt_pi]
  intro j
  fin_cases j <;> simp only [reference,line] <;>
    first | exact continuousAt_const | exact continuousAt_id.div (continuousAt_id.const_add 1) h.ne'

theorem scaled_line (i : e^2=1) (l : 0≤s) :
    rescale (e*shrink s) (line (e*s))=reference s := by
  funext j
  fin_cases j <;> simp [line,rescale,reference,signed_cube i l]
  rw [div_mul_eq_mul_div,←mul_assoc,←pow_two,i,one_mul]

theorem local_limit (g : MarkedReturn P Y W y) (i : e^2=1) (l : 0≤s)
    (k : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => scaled (P n) (y n) e (u n)-reference (u n)) atTop (𝓝 0) := by
  have b := (g.line_data (e*s)).comp (tendsto_id.prodMk (k.const_mul e))
  have a := ((shrink_cont l).tendsto.comp k).const_mul e
  have v := (scale_continuous.tendsto _).comp (a.prodMk_nhds b)
  have m := v.sub ((reference_cont l).tendsto.comp k)
  simp only [Function.comp_def,id_eq,scaled_line i l,sub_self] at m
  exact m
end Radial

end

/-! ## Uniform radial data on the entire interior return, with both signs -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

theorem core_uniform (g : MarkedReturn P Y W y) (i : e^2=1) (l : 0<ε) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0≤s → base (y n) e s∈core (P n) →
      ‖scaled (P n) (y n) e s-reference s‖<ε := by
  by_contra! h
  obtain ⟨φ,k,m⟩ := frequently_iff_seq_forall.mp h
  choose r a b v using m
  by_cases j : Tendsto r atTop atTop
  · have f : Far (P ∘ φ) Y W (y ∘ φ) r e := ⟨g.sub k,i,j,Eventually.of_forall b⟩
    have u := (f.jet_limit.sub (reference_end j)).norm
    rw [sub_self,norm_zero] at u
    obtain ⟨n,t⟩ := (u.eventually_lt_const l).exists
    exact t.not_ge (v n)
  rw [tendsto_atTop] at j
  push Not at j
  obtain ⟨R,w⟩ := j
  have u : ∃ᶠ n in atTop, r n ∈ Icc 0 R := w.mono fun n h => ⟨a n,h.le⟩
  obtain ⟨s,p,d,c,z⟩ := (isCompact_Icc.tendsto_subseq' u)
  have y₀ := (local_limit (g.sub (k.comp c.tendsto_atTop)) i p.1 z).norm
  rw [norm_zero] at y₀
  obtain ⟨n,t⟩ := (y₀.eventually_lt_const l).exists
  exact t.not_ge (v (d n))

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Far.load_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.lens_solves
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Far.axial
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Far.jet_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.scaled_line
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.local_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.core_uniform
