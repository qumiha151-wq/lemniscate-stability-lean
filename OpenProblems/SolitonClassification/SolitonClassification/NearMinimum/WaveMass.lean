import SolitonClassification.NearMinimum.FrequencyLimit

/-! # Phase convergence in true arclength from each first cut -/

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
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (center endTime density mass waveHeight)

def clockPhase (p : Profile) (e σ s t : ℝ) :=
  Wave.phase p.slow (parameter e s) e σ (parameter e t)

def clockScaled (p : Profile) (e σ s t : ℝ) :=
  clockPhase p e σ s t/(D*p.A)^2

theorem slope (i : e^2=1) (σ : ℝ) (h : ∀ y ∈ Icc s T, 0<mag (sample p e y))
    (k : t∈Icc s T) : HasDerivAt (clockScaled p e σ s) (rate p e t) t := by
  let a := parameter e s
  let b := parameter e t
  have m : Wave.Lit p.slow (min a b) (max a b) := by
    intro x g
    obtain ⟨y,l,rfl⟩ := (parameter_c e).continuousOn.surjOn_uIcc
      (left_mem_Icc.mpr (k.1.trans k.2)) k (show x∈uIcc a b from g)
    exact strength _ i (h y l)
  have c := m.derivative (left_mem_uIcc) (right_mem_uIcc) e σ
  have f := (((hasDerivAt_id' t).const_mul D).sub_const halfTime).const_mul e
  have r := ((c.sub_const crest).comp t f).div_const ((D*p.A)^2)
  apply r.congr_deriv
  have d := D_pos
  have l := p.Ap
  change e*p.slow.clock (parameter e t)*(e*(D*1))/(D*p.A)^2=_
  rw [rate]
  field_simp
  linear_combination p.slow.clock (parameter e t)*i

theorem change_control (i : e^2=1) (σ : ℝ)
    (h : ∀ y ∈ Icc s T, 0<mag (sample p e y))
    (g : ∀ y ∈ Icc s T, |rate p e y-density y|<ε)
    (k : t∈Icc s T) :
    |clockScaled p e σ s t-Ray.mass t| ≤ |clockScaled p e σ s s-Ray.mass s|+ε*(t-s) := by
  have j := Ray.travel (f:=fun x => clockScaled p e σ s x-Ray.mass x) (C:=ε) k.1 (by
    intro x l
    have m : x∈Icc s T := ⟨l.1,l.2.trans k.2⟩
    exact ⟨_,(slope i σ h m).sub (Ray.mass_d x),(g x m).le⟩)
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans j))

end Radial

end

/-! ## The initial phase contributes no limiting mass -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

theorem original (p : Profile) (e σ s : ℝ) :
    |clockPhase p e σ s s|≤angleCap+|crest| := by
  rw [clockPhase,Wave.phase,Wave.start_eq]
  have g := Ray.start_bound (σ*e*p.slow.m (parameter e s))
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  rw [angleCap,abs_le]
  constructor
  · linarith only [g.1,neg_le_abs (BernoulliGeometry.arc (-(π/2))),abs_nonneg crest]
  linarith only [g.2,le_abs_self crest,abs_nonneg (BernoulliGeometry.arc (-(π/2)))]

theorem frequency_high (a : Short P Y W) :
    Tendsto (fun n => (D*(P n).A)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2≠0)).comp (a.high.const_mul_atTop D_pos)

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem initial_limit :
    Tendsto (fun n => clockScaled (P n) e σ (u n) (u n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((frequency_high d.center.short).const_div_atTop (angleCap+|crest|))
  filter_upwards with n
  rw [Real.norm_eq_abs,clockScaled,abs_div,abs_of_nonneg (sq_nonneg (D*(P n).A))]
  exact div_le_div_of_nonneg_right (original _ _ _ _) (sq_nonneg _)

theorem error :
    Tendsto (fun n => |clockScaled (P n) e σ (u n) (u n)-Ray.mass (u n)|) atTop (𝓝 0) := by
  have k := (d.initial_limit.sub ((Ray.mass_cont.tendsto _).comp d.approach)).abs
  simpa only [Ray.mass_zero,sub_zero,abs_zero,Function.comp_def] using k

end Selected
end Radial

end

/-! ## Uniform scaled phase convergence on every fixed partial wave -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem uniform_phase (m : 0<T) (w : T<endTime) (p : 0<ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (u n) T,
      |clockScaled (P n) e σ (u n) t-Ray.mass t|<ε := by
  let β := (ε/2)/(T+1)
  have b : 0<β := by unfold β; positivity
  obtain ⟨C,a,l⟩ := d.lower w
  filter_upwards [l,d.uniform_rate w b,d.error.eventually_lt_const (_root_.half_pos p),
    d.approach.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with n g k h s t j
  have r := change_control i σ (fun x v => a.trans_le (g x v)) k j
  refine r.trans_lt ?_
  have y := mul_le_mul_of_nonneg_left (show t-u n≤T+1 by linarith only [j.2,s]) b.le
  rw [show β*(T+1)=ε/2 from div_mul_cancel₀ _ (by positivity)] at y
  linarith only [y,h]

theorem at_time (m : t∈Ico 0 endTime) (l : Tendsto r atTop (𝓝 t))
    (j : ∀ᶠ n in atTop, u n≤r n) :
    Tendsto (fun n => clockScaled (P n) e σ (u n) (r n)) atTop (𝓝 (Ray.mass t)) := by
  obtain ⟨T,b,c⟩ := exists_between m.2
  have k : Tendsto (fun n => clockScaled (P n) e σ (u n) (r n)-Ray.mass (r n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε p
    filter_upwards [d.uniform_phase (m.1.trans_lt b) c p,j,l.eventually_lt_const b] with n h a u
    rw [Real.dist_eq,sub_zero]
    exact h _ ⟨a,u.le⟩
  have z := k.add ((Ray.mass_cont.tendsto _).comp l)
  simpa only [zero_add,Function.comp_def,sub_add_cancel] using z

theorem peak : Tendsto (fun n => Wave.phase (P n).slow (parameter e (u n)) e σ 0/
    (D*(P n).A)^2) atTop (𝓝 (Ray.mass Ray.center)) := by
  have h := d.at_time ⟨cpos.le,cend⟩ tendsto_const_nhds
    ((d.approach.eventually_lt_const cpos).mono fun _ a => a.le)
  simpa only [clockScaled,clockPhase,center_param] using h

end Selected
end Radial

end

/-! ## Recover the actual wave time based at the first section -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

def based (p : Profile) (x e s t : ℝ) := s+run p x e s/(D*p.A)*t

theorem run_based (p : Profile) (i : e^2=1) (x s t : ℝ) :
    run p x e (based p x e s t)=run p x e s*(1+t) := by
  have h := run_diff p i x s (based p x e s t)
  rw [based,add_sub_cancel_left,←mul_assoc,mul_div_cancel₀ _ (mul_pos D_pos p.Ap).ne'] at h
  unfold based
  linarith only [h]

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem based_limit (h : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => based (P n) (y n) e (u n) (r n)) atTop (𝓝 t) := by
  simpa only [zero_add,one_mul,based] using d.approach.add (d.factor.mul h)

theorem uniform (w : T<endTime) :
    TendstoUniformlyOn
      (fun n t => clockScaled (P n) e σ (u n) (based (P n) (y n) e (u n) t))
      Ray.mass atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε a
  apply on_intervals tendsto_const_nhds tendsto_const_nhds
  intro φ g t h r m v
  have k := d.sub g
  have x := k.at_time ⟨h.1,h.2.trans_lt w⟩ (k.based_limit v) (by
    filter_upwards [k.factor.eventually_const_lt zero_lt_one] with n l
    exact le_add_of_nonneg_right (mul_nonneg l.le (m n).1))
  have p := ((Ray.mass_cont.tendsto _).comp v).dist x
  rw [dist_self] at p
  exact p.eventually_lt_const a

end Selected
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.slope
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.change_control
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.initial_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.uniform_phase
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.peak
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.run_based
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.uniform
