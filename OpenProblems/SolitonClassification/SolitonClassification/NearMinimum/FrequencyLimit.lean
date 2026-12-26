import SolitonClassification.NearMinimum.CountedWave

/-! # A nondegenerate inner stress bound and uniform frequency convergence -/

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


theorem band_floor (a : Track Z S T f v) (b : Signed σ v) (l : ℝ) :
    ∃ c>0, ∀ᶠ n in atTop, ∀ x ∈ Icc l ((Z n).lag (f n) T), c≤mag ((Z n).zoom (f n) x) := by
  obtain ⟨C,g⟩ := budgets (M:=cover T) (by linarith only [a.pass.cover_large])
  obtain ⟨r,p,m⟩ := a.covered g b
  have k := min_le_right l r
  have h : Continuous (fun x => mag (ice v x)) := mag_c.comp (continuous_iff_continuousAt.mpr fun x =>
    (travel_d 0 0 v x).continuousAt)
  obtain ⟨t,_,q⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr k) h.continuousOn
  have z := _root_.half_pos (signed_positive b t)
  have e := a.pass.factor_pos
  have j : ∀ᶠ n in atTop, ∀ x ∈ Icc (min l r) r,
      mag (ice v t)/2 < mag ((Z n).zoom (f n) x) := by
    apply on_intervals tendsto_const_nhds tendsto_const_nhds
    intro φ i u w y _ d
    exact ((mag_c.tendsto _).comp ((a.sub i).zoom d)).eventually_const_lt
      ((half_lt_self (signed_positive b t)).trans_le (q w))
  refine ⟨min (mag (ice v t)/2) (r/factor T),lt_min z (div_pos p e),?_⟩
  filter_upwards [j,m] with n u w x s
  rcases le_total x r with i|i
  · exact (min_le_left _ _).trans (u x ⟨(min_le_left _ _).trans s.1,i⟩).le
  refine (min_le_right _ _).trans ((div_le_iff₀ e).mpr ?_)
  rw [mul_comm]
  exact i.trans (w x ⟨i,s.2⟩).2

theorem frequent_floor (a : Before Z S f v u w) (b : Track Z S T f v)
    (c : Signed σ v) (h : w≠Spiral.axis) :
    ∃ C>0, ∃ᶠ n in atTop, ∀ t ∈ Icc (u n) T, C≤mag ((Z n).z t) := by
  obtain ⟨l,m⟩ := a.finite_past h
  obtain ⟨r,k,g⟩ := band_floor b c l
  refine ⟨r,k,(m.and_eventually g).mono ?_⟩
  intro n v₀ t j
  have p : Monotone ((Z n).lag (f n)) :=
    fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (Z n).pos_sq.le
  have i := v₀.2 _ ⟨v₀.1.trans (p j.1),p j.2⟩
  rwa [Layer.zoom_lag] at i

end Radial

end

/-! ## Uniform lower bound for the inner stress of every selected cut -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem floor :
    ∃ C>0, ∀ᶠ n in atTop, ∀ t ∈ Icc (u n) Ray.center, C≤mag (sample (P n) e t) := by
  obtain ⟨w,a,h⟩ := d.limit
  have m : w≠Spiral.axis := by
    intro l
    have k := (inlet_data a).1
    simp [Excess.flip,l,Spiral.axis] at k
  by_contra! z
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have j : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ B using fun n => ((z (δ n) (by unfold δ; positivity)).and_eventually
    (eventually_ge_atTop n)).exists
  choose t s k using fun n => (B n).1
  have b : Tendsto φ atTop atTop := tendsto_atTop_mono (fun n => (B n).2) tendsto_id
  let g := d.sub b
  have r := g.toSide.before (g.between.mono fun _ v => v.2) g.approach (h.comp b)
  obtain ⟨C,q,i⟩ := frequent_floor r g.last.track g.last.sign m
  obtain ⟨n,l,v⟩ := (i.and_eventually (j.eventually_lt_const q)).exists
  exact (l _ (s n)).not_gt ((k n).trans v)

end Selected
end Radial

end

/-! ## Uniform separation of the leading frequency and the lower order force -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


def rate (p : Profile) (e t : ℝ) := p.slow.clock (parameter e t)/(D*p.A^2)

def driftRate (p : Profile) (i : e^2=1) (t : ℝ) := √(2*(chart p e i).weight t)/2

theorem rate_eq (p : Profile) (i : e^2=1) (t : ℝ) :
    rate p e t-driftRate p i t=
      p.slow.m (parameter e t)*(e*sample p e t 2)*Excess.unit p^2/
        (2*mag (sample p e t)) := by
  have d := D_pos
  have a := p.Ap
  have h := unit_pos p
  have k : p.slow.w (parameter e t)=D^2*(chart p e i).weight t := by
    rw [weight_eq,mul_div_cancel₀ _ (sq_pos_of_pos d).ne']
  have r : p.slow.r (parameter e t)=D*√(2*(chart p e i).weight t) := by
    rw [Motion.r,k,mul_left_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq d.le]
  have w : p.slow.w (parameter e t)=D^2*Excess.unit p^4*mag (sample p e t) := by
    change _=D^2*Excess.unit p^4*mag ((chart p e i).z t)
    rw [k,Layer.weight]
    change D^2*((Excess.unit p^2)^2*_)=_
    ring
  have l : e*sample p e t 2= -p.slow.F (parameter e t)/D := by
    let s := p.arcAt (parameter e t)
    change e*((e*Excess.unit p)^3* -p.orbit.F s)= -(p.c.force s/p.A)/D
    rw [Excess.signed_cube i,p.orbit_force]
    field_simp
    linear_combination (-p.c.force s)*i
  rw [rate,Motion.clock,show p.slow.h=p.A^2 from rfl,r,w,driftRate,l]
  by_cases m : mag (sample p e t)=0
  · rw [m];field_simp;ring
  field_simp
  have b := congrArg (fun x : ℝ => x^2) (unit_cancel p)
  ring_nf at b ⊢
  rw [b,one_mul]

end Radial

end

/-! ## Control through every fixed compact portion of the outgoing wave -/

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

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem lower (w : T<endTime) :
    ∃ C>0, ∀ᶠ n in atTop, ∀ t ∈ Icc (u n) T, C≤mag (sample (P n) e t) := by
  obtain ⟨K,j,k⟩ := d.floor
  refine ⟨min K 1,lt_min j one_pos,?_⟩
  apply on_intervals d.approach tendsto_const_nhds
  intro φ g t h r m v
  rcases h.1.eq_or_lt with l|l
  · subst t
    filter_upwards [g.eventually k,v.eventually_lt_const cpos] with n a b
    exact (min_le_left _ _).trans (a _ ⟨(m n).1,b.le⟩)
  have a := d.center.short
  have p := (a.weight i ⟨l.le,h.2.trans w.le⟩).comp (g.prodMk v)
  have z := (a.scale.comp g).pow 2
  rw [zero_pow (by decide : 2≠0)] at z
  filter_upwards [z.eventually_lt p (Ray.height_pos ⟨l,h.2.trans_lt w⟩)] with n b
  change (Excess.unit (P (φ n))^2)^2 <
    (Excess.unit (P (φ n))^2)^2*mag (sample (P (φ n)) e (r n)) at b
  exact (min_le_right _ _).trans (one_lt_of_lt_mul_left₀ (sq_nonneg _) b).le

theorem light (h : t∈Icc 0 endTime) (g : Tendsto r atTop (𝓝 t)) :
    ∃ H>0, ∀ᶠ n in atTop, |sample (P n) e (r n) 2|≤H := by
  have a := (d.center.short.norm_load i h).comp (tendsto_id.prodMk g)
  let H := (1-γ*t)^2+1
  have j : 0<H := by unfold H;positivity
  refine ⟨√H,Real.sqrt_pos.mpr j,?_⟩
  filter_upwards [a.eventually_lt_const (show (1-γ*t)^2<H by unfold H;linarith)] with n k
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt j.le]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans k.le

end Selected
end Radial

end

/-! ## Uniform frequency limit, including the degenerating endpoint -/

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

theorem rate_bound (p : Profile) (i : e^2=1) (c : 0<C) (h : 0<H)
    (w : C≤mag (sample p e t)) (b : |sample p e t 2|≤H) :
    |rate p e t-driftRate p i t|≤ H*Excess.unit p^2/(2*C) := by
  have m := p.slow.m_bound (strength p i (c.trans_le w))
  rw [rate_eq p i,abs_div,abs_mul,abs_mul,abs_mul,
    show |e|=1 by rw [←Real.sqrt_sq_eq_abs,i,Real.sqrt_one],
    one_mul,abs_of_pos (mul_pos two_pos (c.trans_le w)),abs_of_nonneg (sq_nonneg (Excess.unit p))]
  apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul_of_nonneg_left w two_pos.le)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul m b (abs_nonneg _) one_pos.le).trans_eq (one_mul H)) (sq_nonneg _)

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem rate_limit (w : T<endTime) (h : t∈Icc 0 T)
    (a : ∀ n, r n∈Icc (u n) T) (g : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => rate (P n) e (r n)) atTop (𝓝 (density t)) := by
  obtain ⟨C,c,m⟩ := d.lower w
  have b : t∈Icc 0 endTime := ⟨h.1,h.2.trans w.le⟩
  obtain ⟨H,l,k⟩ := d.light b g
  have u := (d.center.short.scale.const_mul H).div_const (2*C)
  rw [mul_zero,zero_div] at u
  have q : Tendsto (fun n => rate (P n) e (r n)-driftRate (P n) i (r n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ u
    filter_upwards [m,k] with n p j
    exact rate_bound _ i c l (p _ (a n)) j
  have y : Tendsto (fun n => driftRate (P n) i (r n)) atTop (𝓝 (density t)) :=
    (((d.center.short.weight i b).comp (tendsto_id.prodMk g)).const_mul 2).sqrt.div_const _
  simpa using q.add y

theorem uniform_rate (w : T<endTime) (p : 0<ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (u n) T, |rate (P n) e t-density t|<ε := by
  apply on_intervals d.approach tendsto_const_nhds
  intro φ g t h r m v
  have b := (((d.sub g).rate_limit w h m v).sub ((Ray.density_cont.tendsto _).comp v)).abs
  rw [sub_self,abs_zero] at b
  exact b.eventually_lt_const p

end Selected
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.frequent_floor
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.floor
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.rate_eq
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.lower
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.light
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.rate_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.uniform_rate
