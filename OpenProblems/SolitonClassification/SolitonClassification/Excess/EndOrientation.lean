import SolitonClassification.Excess.UniformReturn

/-! # An end chart and the first signed departure -/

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

/-- A selected departure seen through one of the two end charts. -/
structure EndData (P : ℕ → Profile) (Y W : ℝ → ℂ) {e : ℝ} (i : e^2=1)
    (f : ℕ → ℝ) (v : Vector4) (σ : ℝ) : Prop where
  short : Short P Y W
  track : Track (endArc P e i) (ρ/2) Ray.center f v
  sign : Signed σ v

theorem selectEnd (g : Short P Y W) (i : e^2=1) :
    ∃ φ, StrictMono φ ∧ ∃ f v σ, EndData (P ∘ φ) Y W i f v σ := by
  have h : Passage (endArc P e i) (ρ/2) Ray.center := by
    refine ⟨g.front i,cpos,cend,?_,?_⟩
    · exact fun t j => g.norm_load i ⟨j.1,j.2.trans cend.le⟩
    exact fun t j => g.weight i ⟨j.1,j.2.trans cend.le⟩
  obtain ⟨φ,l,f,v,m⟩ := h.marked
  obtain ⟨σ,u⟩ := m.sign
  exact ⟨φ,l,f,v,σ,g.sub l.tendsto_atTop,⟨m,h.sub l.tendsto_atTop⟩,u⟩

namespace EndData
variable (d : EndData P Y W i f v σ)
include d

theorem sub (u : Tendsto φ atTop atTop) :
    EndData (P ∘ φ) Y W i (f ∘ φ) v σ :=
  ⟨d.short.sub u,d.track.sub u,d.sign⟩

theorem reading : ∃ y, Reading (endArc P e i) Ray.center σ y := by
  obtain ⟨U,V,k⟩ := (d.short.half i).axial
  exact ⟨_,d.track.reading d.sign k⟩

theorem load_limit (h : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => (P n).D*point (P n) e (W 0) (y n)) atTop (𝓝 1) := by
  have a := ((d.short.generator 0).mul (d.short.position i ⟨le_rfl,Ray.endTime_pos.le⟩)).comp
    (tendsto_id.prodMk h)
  simp only [Function.comp_def,id_eq,mul_zero,sub_zero,Complex.ofReal_one,one_mul] at a
  exact a

end EndData
end Winding

end

/-! ## Sign of the tangent at the first contact -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

namespace EndData
variable (d : EndData P Y W i f v σ)
include d

theorem signed : 0< -σ*v 2 := by
  obtain ⟨q,h⟩ := d.sign.inlet
  have r := (h.triple le_rfl).2.2
  rw [ice_zero] at r
  simpa [flip,neg_mul] using r

theorem first :
    ∀ᶠ n in atTop, 0<σ*(tangent (P n) e (W 0) (f n)).im := by
  have a := (Complex.continuous_conj.tendsto _).comp (d.load_limit d.track.center)
  have b : Tendsto (fun n => loadVector (sample (P n) e (f n))) atTop (𝓝 (loadVector v)) := by
    have h : Continuous loadVector := by unfold loadVector;fun_prop
    exact (h.tendsto v).comp d.track.seed
  have h := (Complex.continuous_im.tendsto _).comp (b.mul a)
  simp only [Function.comp_def,map_one,mul_one,load_im] at h
  have r := (h.const_mul (-σ)).eventually_const_lt d.signed
  filter_upwards [r] with n j
  let L := (P n).D*point (P n) e (W 0) (f n)
  let T := tangent (P n) e (W 0) (f n)
  rw [point_load (P n) i d.short.peak] at j
  change 0 < -σ*(L*conj T*conj L).im at j
  rw [mul_right_comm,Complex.mul_conj,Complex.im_ofReal_mul,Complex.conj_im,
    neg_mul,mul_neg,mul_neg,neg_neg] at j
  have a : 0 < (σ*T.im)*Complex.normSq L := by linarith only [j]
  exact pos_of_mul_pos_left a (Complex.normSq_nonneg _)

end EndData
end Winding

end

/-! ## The real lift cannot cross the opposite direction before first contact -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem axial (a : ‖v-Spiral.axis‖≤ρ) : 0<v 3 := by
  have k := (norm_le_pi_norm (v-Spiral.axis) 3).trans a
  change ‖v 3-1‖≤ρ at k
  rw [Real.norm_eq_abs] at k
  have r : ρ<1 := by unfold ρ;norm_num
  linarith only [(abs_le.mp k).1,r]

theorem radial (g : Short P Y W) (i : e^2=1) (h : t ∈ Ico (-(ρ/2)) 0)
    (l : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => tangent (P n) e (W 0) (y n)) atTop (𝓝 1) := by
  have u := (((g.radial_velocity i (entry_strip h)).comp (tendsto_id.prodMk l)).neg).mul_const
    (conj (W 0))
  simp only [neg_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,g.peak,one_pow,Complex.ofReal_one,
    Function.comp_def,id_eq] at u
  exact u

namespace EndData
variable (d : EndData P Y W i f v σ)
include d

theorem before :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-(ρ/2)) (f n), tangent (P n) e (W 0) t ≠ -1 := by
  apply on_intervals tendsto_const_nhds d.track.center
  intro φ u t h y j l
  rcases h.2.eq_or_lt with a|a
  · subst t
    have m := (Complex.continuous_re.tendsto _).comp ((d.sub u).load_limit l)
    rw [Complex.one_re] at m
    filter_upwards [m.eventually_const_lt zero_lt_one,u.eventually d.track.hit] with n b k
    have c : 0<(loadVector (sample (P (φ n)) e (y n))).re :=
      (load_re _).symm ▸ axial (k.closed (j n))
    intro r
    rw [point_load (P (φ n)) i d.short.peak,r,map_neg,map_one,mul_neg,mul_one,Complex.neg_re] at c
    exact (neg_pos.mp c).not_ge b.le
  exact (radial (d.short.sub u) i ⟨h.1,a⟩ l).eventually_ne (by norm_num)

end EndData
end Winding

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Winding.selectEnd
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.reading
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.load_limit
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.first
#print axioms ClosedSimilarity.Limits.Excess.Winding.radial
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.before
