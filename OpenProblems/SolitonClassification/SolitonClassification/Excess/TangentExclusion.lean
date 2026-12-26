import SolitonClassification.Excess.EndOrientation

/-! # Positive projection and exclusion of the initial tangent up to every interior phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem positive_drop (b : Signed σ v) (h : 0≤t) : 0<drop (ice v t) := by
  obtain ⟨q,u⟩ := b.inlet
  have a : 0<drop (ice (flip σ v) t) := u.drop_pos.trans_le (u.drop_order h)
  rwa [←flip_ice b.sq,flip_drop b.sq] at a

theorem prevents (p : Profile) (i : e^2=1) (h : ‖E‖=1)
    (k : mag (sample p e t)*‖p.D*point p e E t-1‖<drop (sample p e t)) :
    tangent p e E t ≠ 1 := by
  intro j
  let z := sample p e t
  have w : loadVector z=p.D*point p e E t := by rw [point_load p i h,j,map_one,mul_one]
  have a := Complex.re_le_norm (-(stressVector z*conj (loadVector z-1)))
  rw [norm_neg,norm_mul,RCLike.norm_conj,stress_norm] at a
  change mag z*‖p.D*point p e E t-1‖<drop z at k
  rw [←w] at k
  apply k.not_ge
  refine le_trans ?_ a
  simp only [Complex.neg_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,load_re,load_im,drop,rad]
  have m : (stressVector z).re=z 0^2/2 := by simp [stressVector,sq]
  have l : (stressVector z).im=z 1 := by simp [stressVector,sq]
  rw [m,l]
  linarith only [sq_nonneg (z 0)]

variable {w : ℝ → Vector4}

theorem mag_upper (u : Solves (driven a (a*b)) w) (r : s≤t) (m : 0<M)
    (h : ∀ x ∈ Icc s t, Band M a b (w x)) :
    mag (w t) ≤ mag (w s)+M*(t-s) := by
  have d := Ray.rises r (f:=fun x => M*x-mag (w x)) (by
    intro x j
    have v := h x j
    have z : |w x 2|≤M := by
      apply le_of_sq_le_sq _ m.le
      rw [sq_abs]
      exact (le_add_of_nonneg_right (sq_nonneg (w x 3))).trans v.sq
    have l : |slope (w x)|≤1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (osc v.pos)
    refine ⟨_,(hasDerivAt_const_mul M).sub (dMag u v.pos),sub_nonneg.mpr ?_⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact (mul_le_mul z l (abs_nonneg _) m.le).trans_eq (mul_one _))
  linarith only [d]
end Winding

end

/-! ## Propagation of a strict projection inequality over a long fast interval -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

variable {w : ℝ → Vector4}

theorem propagate (g : Budget M C) (u : Solves (driven a (a*b)) w) (r : s≤t)
    (h : ∀ x ∈ Icc s t, Zone M a b (w x)) (k : gate M C+2*C < drop (w s))
    (b₀ : 0≤q) (j : M*q≤1/24) (z : mag (w s)*q<gate M C) :
    mag (w t)*q<drop (w t) := by
  have y : ∀ x ∈ Icc s t, Band M a b (w x) := by
    intro x m
    exact (g.large (h x m) (g.carry u m.1 (fun v i => h v ⟨i.1,i.2.trans m.2⟩) k).1.le).1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mag_upper u r g.m_pos y) b₀) ?_
  linarith only [z,k,(g.carry u r h k).2,mul_le_mul_of_nonneg_right j (sub_nonneg.mpr r)]

abbrev bandSize := cover Ray.center
theorem transfer (g : Budget bandSize C) (d : Layer) (u : d.a≠0) (r : 0<s)
    (h : ∀ x ∈ Icc a t, Zone bandSize d.rate d.pitch (d.z x))
    (i : s≤d.lag a t) (k : gate bandSize C+2*C < drop (d.zoom a s))
    (b₀ : 0≤q) (j : bandSize*q≤1/24) (z : mag (d.zoom a s)*q<gate bandSize C) :
    mag (d.z t)*q<drop (d.z t) := by
  have v : ∀ x ∈ Icc s (d.lag a t), Zone bandSize d.rate d.pitch (d.zoom a x) := by
    intro x m
    apply h (a+d.d^2*x)
    have l := mul_le_mul_of_nonneg_left m.2 d.pos_sq.le
    refine ⟨le_add_of_nonneg_right (mul_nonneg d.pos_sq.le (r.le.trans m.1)),?_⟩
    exact (add_le_add_right l _).trans_eq (d.exact_time a t)
  have l := propagate g (d.flow u a) i v k b₀ j z
  rwa [Layer.zoom_lag] at l

end Winding

end

/-! ## Exclusion throughout each fixed interval of the fast departure -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

namespace EndData
variable (d : EndData P Y W i f v σ)
include d

theorem finite (s : ℝ) {u : ℕ → ℝ} (j : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) s,
      mag ((endArc P e i n).zoom (f n) x)*u n < drop ((endArc P e i n).zoom (f n) x) := by
  apply on_intervals tendsto_const_nhds tendsto_const_nhds
  intro φ h t m y _ w
  have v := (d.sub h).track.zoom w
  have a := ((mag_c.tendsto _).comp v).mul (j.comp h)
  rw [mul_zero] at a
  exact a.eventually_lt ((drop_c.tendsto _).comp v) (positive_drop d.sign m.1)

theorem exclude_zero (l : Tendsto y atTop (𝓝 0)) (w : ∀ n, f n≤y n) :
    ∀ᶠ n in atTop, tangent (P n) e (W 0) (y n) ≠ 1 := by
  let Z := endArc P e i
  let u := fun n => ‖(P n).D*point (P n) e (W 0) (y n)-1‖
  have j : Tendsto u atTop (𝓝 0) := by
    have h := ((d.load_limit l).sub_const 1).norm
    rwa [sub_self,norm_zero] at h
  obtain ⟨C,g⟩ := budgets (M:=bandSize) (by linarith only [d.track.pass.cover_large])
  obtain ⟨s,r,k⟩ := d.track.start bandSize C d.sign
  have a := ((mag_c.tendsto _).comp (d.track.value s)).mul j
  rw [mul_zero] at a
  have b := j.const_mul bandSize
  rw [mul_zero] at b
  filter_upwards [d.finite s j,k,d.track.near l,d.track.small_pitch,
    a.eventually_lt_const g.gate_pos,b.eventually_lt_const (by norm_num : (0:ℝ)<1/24)]
    with n m z h p c v₀
  apply prevents _ i d.short.peak
  change mag ((Z n).z (y n))*u n < drop ((Z n).z (y n))
  rcases le_total s ((Z n).lag (f n) (y n)) with x|x
  · exact transfer g (Z n) p.1 r h x z (norm_nonneg _) v₀.le c
  have b : 0≤(Z n).lag (f n) (y n) := div_nonneg (sub_nonneg.mpr (w n)) (Z n).pos_sq.le
  have b₀ := m _ ⟨b,x⟩
  rwa [Layer.zoom_lag] at b₀

end EndData
end Winding

end

/-! ## After contact the tangent avoids the positive real ray up to any interior phase -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem stress_right (l : Layer) (t : ℝ) :
    0≤(layerStress l t 1).re := by
  rw [layerStress,mul_one,←Complex.ofReal_pow,Complex.re_ofReal_mul]
  have h : (stressVector (l.z t)).re=l.z t 0^2/2 := by simp [stressVector,sq]
  rw [h]
  positivity

theorem forward_exclusion (g : Short P Y W) (i : e^2=1) (j : t∈Ioo 0 Ray.endTime)
    (l : Tendsto y atTop (𝓝 t)) :
    ∀ᶠ n in atTop, tangent (P n) e (W 0) (y n) ≠ 1 := by
  have w := (Complex.continuous_re.tendsto _).comp
    ((g.stress i (Ioo_subset_Icc_self j)).comp (tendsto_id.prodMk l))
  simp only [Function.comp_def,id_eq,Complex.neg_re,Complex.ofReal_re] at w
  filter_upwards [w.eventually_lt_const (neg_lt_zero.mpr (Ray.height_pos j))] with n h
  intro r
  rw [r] at h
  exact h.not_ge (stress_right _ _)

theorem EndData.after (d : EndData P Y W i f v σ) (j : s<Ray.endTime) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (f n) s, tangent (P n) e (W 0) t ≠ 1 := by
  apply on_intervals d.track.center tendsto_const_nhds
  intro φ u t h y k l
  rcases h.1.eq_or_lt with a|a
  · subst t
    exact (d.sub u).exclude_zero l (fun n => (k n).1)
  exact forward_exclusion (d.short.sub u) i ⟨a,h.2.trans_lt j⟩ l

end Winding

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Winding.positive_drop
#print axioms ClosedSimilarity.Limits.Excess.Winding.prevents
#print axioms ClosedSimilarity.Limits.Excess.Winding.mag_upper
#print axioms ClosedSimilarity.Limits.Excess.Winding.propagate
#print axioms ClosedSimilarity.Limits.Excess.Winding.transfer
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.finite
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.exclude_zero
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.after
