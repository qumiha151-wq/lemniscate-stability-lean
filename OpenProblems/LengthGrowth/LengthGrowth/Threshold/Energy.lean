import LengthGrowth.Threshold.Curvature
import LengthGrowth.ActualFlow.NashSharp

/-! # Sharp transfer of the energy coefficient and a gap for every winding -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

/-- The reciprocal bending scale for the model 32 t E^4 = B^2. -/
def model (B t : ℝ) := ((2/B^2)*t)^((1:ℝ)/4)
def energyScale (t : ℝ) := 32 * (t * c.energy t^4)

theorem model_pos {B t : ℝ} (hb : 0 < B) (ht : 0 < t) : 0 < model B t := by
  unfold model
  positivity

theorem model_fourth {B t : ℝ} (hb : 0 < B) (ht : 0 < t) :
    model B t ^ 4 = 2/B^2*t := by
  unfold model
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem model_deriv {B t : ℝ} (hb : 0 < B) (ht : 0 < t) :
    HasDerivAt (model B) (1/(2*B^2*model B t^3)) t := by
  have h := ((hasDerivAt_id' t).const_mul (2/B^2)).rpow_const
    (p:=(1:ℝ)/4) (Or.inl (by positivity))
  have d : HasDerivAt (model B) (deriv (model B) t) t := h.differentiableAt.hasDerivAt
  have e : (model B)^4 =ᶠ[𝓝 t] fun s => (2/B^2)*s :=
    (lt_mem_nhds ht).mono (fun _ hs => model_fourth hb hs)
  have v := (d.pow 4).unique (((hasDerivAt_id' t).const_mul (2/B^2)).congr_of_eventuallyEq e)
  norm_num at v
  have hp := model_pos hb ht
  apply d.congr_deriv
  field_simp at v ⊢
  linarith only [v]

theorem below {B t : ℝ} (hb : 0 < B) (ht : 0 < t)
    (h : energyScale c t ≤ B^2) : 2*c.energy t * model B t ≤ 1 := by
  have he := c.energy_pos ht.le
  have hp := model_pos hb ht
  apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by norm_num : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,model_fourth hb ht]
  field_simp
  unfold energyScale at h
  linarith only [h]

theorem speed {B : ℝ} (hb : 0 < B) {t : ℝ} (ht : 0 ≤ t) :
    c.lengthRate t ≤ B*c.dissipation t/(4*c.energy t^2) + 2*c.energy t^3/B := by
  have he := c.energy_pos ht
  field_simp
  apply le_of_mul_le_mul_left _ he
  linarith only [sq_nonneg (B*c.lengthRate t-4*c.energy t^3),
    mul_le_mul_of_nonneg_left (c.lengthRate_sq_le ht) (sq_nonneg B)]

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def envelope (B t : ℝ) :=
  c.length t - B/(4*c.energy t) - B/2 * model B t

theorem envelope_rate (hf : c.IsNormalFEF) {B t : ℝ} (hb : 0 < B) (ht : 0 < t) :
    HasDerivAt (envelope c B) (deriv (envelope c B) t) t ∧
      (energyScale c t ≤ B^2 → deriv (envelope c B) t ≤ 0) := by
  have he := c.energy_pos ht.le
  have hm := model_pos hb ht
  have a : HasDerivAt (fun s => B/(4*c.energy s)) (B*c.dissipation t/(4*c.energy t^2)) t := by
    apply ((hasDerivAt_const t B).div ((c.energy_hasDerivAt_normal hf ht).const_mul 4)
      (by positivity)).congr_deriv
    field_simp
    ring
  have d := ((c.length_hasDerivAt_normal hf ht).sub a).sub
    ((model_deriv hb ht).const_mul (B/2))
  refine ⟨d.differentiableAt.hasDerivAt,fun h => ?_⟩
  have v : 2*c.energy t^3/B ≤ B/2*(1/(2*B^2*model B t^3)) := by
    have q := pow_le_pow_left₀ (by positivity) (below c hb ht h) 3
    field_simp
    linarith only [q]
  rw [show deriv (envelope c B) t = _ from d.deriv]
  linarith only [v,speed c hb ht.le]

theorem envelope_le (hf : c.IsNormalFEF) {B s t : ℝ} (hb : 0 < B)
    (hs : 0 < s) (hst : s ≤ t) (h : ∀ u ∈ Ioo s t, energyScale c u ≤ B^2) :
    envelope c B t ≤ envelope c B s := by
  rcases hst.eq_or_lt with hst|hst
  · rw [hst]
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope (envelope c B) (deriv (envelope c B)) hst
    (fun x hx => (envelope_rate c hf hb (hs.trans_le hx.1)).1.continuousAt.continuousWithinAt)
    (fun x hx => (envelope_rate c hf hb (hs.trans hx.1)).1)
  have b := (envelope_rate c hf hb (hs.trans hu.1)).2 (h u hu)
  rwa [eq,div_le_iff₀ (sub_pos.mpr hst),zero_mul,sub_nonpos] at b

/-- A finite interval estimate with sharp leading coefficient. -/
theorem scale_transfer (hf : c.IsNormalFEF) {B s t : ℝ} (hb : 0 < B)
    (hs : 0 < s) (hst : s ≤ t) (h : ∀ u ∈ Icc s t, energyScale c u ≤ B^2) :
    U c t ≤ B + 2*c.energy t*c.length s := by
  have ht := hs.trans_le hst
  have he := c.energy_pos ht.le
  have a := envelope_le c hf hb hs hst (fun u hu => h u ⟨hu.1.le,hu.2.le⟩)
  unfold envelope at a
  have q : c.length t - B/(4*c.energy t) - B/2 * model B t ≤ c.length s :=
    a.trans (by have := c.energy_pos hs.le; have := model_pos hb hs
                exact sub_le_self _ (by positivity) |>.trans (sub_le_self _ (by positivity)))
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*c.energy t by positivity)
  have e : 2*c.energy t*(B/(4*c.energy t))=B/2 := by field_simp; norm_num
  rw [U_id]
  linarith only [b,e,mul_le_mul_of_nonneg_left (below c hb ht (h _ ⟨hst,le_rfl⟩)) hb.le]

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

/-- Tail comparison, in an eventual formulation that also handles
coefficient bounds approached from above. -/
theorem tail_scale {B : ℝ} (hb : 0 < B)
    (h : ∀ᶠ t in atTop, energyScale c t ≤ B^2) :
    Tendsto c.energy atTop (𝓝 0) := by
  have a : Tendsto (model B) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2/B^2))
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop (a:=1/2) a)
  · exact Eventually.of_forall c.energy_nonneg
  · filter_upwards [h,eventually_gt_atTop 0] with t hv ht
    exact (le_div_iff₀ (model_pos hb ht)).mpr (by linarith only [below c hb ht hv])

theorem tail_product (hf : c.IsNormalFEF) {B R : ℝ} (hb : 0 < B) (hr : B < R)
    (h : ∀ᶠ t in atTop, energyScale c t ≤ B^2) :
    ∀ᶠ t in atTop, U c t < R := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  have a := (((tail_scale c hb h).const_mul 2).mul_const (c.length s)).const_add B
  rw [mul_zero,zero_mul,add_zero] at a
  filter_upwards [a.eventually_lt_const hr,eventually_ge_atTop s] with t hv ht
  exact lt_of_le_of_lt (scale_transfer c hf hb (hs s le_rfl).2 ht
    (fun u hu => (hs u hu.1).1)) hv

theorem sharp_limsup (hf : c.IsNormalFEF) {B : ℝ} (hb : 0 < B)
    (h : ∀ R > B^2, ∀ᶠ t in atTop, energyScale c t < R) :
    ∀ R > B, ∀ᶠ t in atTop, U c t < R := by
  intro R hR
  obtain ⟨b,b1,b2⟩ := exists_between hR
  exact tail_product c hf (hb.trans b1) b2
    ((h (b^2) (pow_lt_pow_left₀ b1 hb.le (by norm_num))).mono (fun _ ht => ht.le))

theorem critical (hf : c.IsNormalFEF) :
    ∀ r < (4*Real.pi^2)^2, ∃ᶠ t in atTop, r < energyScale c t := by
  intro r hr
  by_contra hn
  have p : 0 < 4*Real.pi^2 := by positivity
  obtain ⟨R,r1,r2⟩ := exists_between (max_lt hr (pow_pos p 2))

  have r0 : 0 < R := (le_max_right _ _).trans_lt r1
  have q := Real.sq_sqrt r0.le
  have a : Real.sqrt R < 4*Real.pi^2 := (Real.sqrt_lt r0.le p.le).mpr r2
  have h : ∀ᶠ t in atTop, energyScale c t ≤ (Real.sqrt R)^2 := by
    rw [q]
    exact (not_frequently.mp hn).mono fun _ ht =>
      (le_of_not_gt ht).trans ((le_max_left _ _).trans r1.le)
  obtain ⟨t,ht,h0⟩ := ((tail_product c hf (Real.sqrt_pos.mpr r0) a h).and
    (eventually_ge_atTop 0)).exists
  exact ht.not_ge (U_floor c h0)

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)
open LengthGrowth.NashConstants

def winding := K c/(2*Real.pi)
def wall := K c^2 + allowance (winding c)

theorem winding_turn : K c = 2*Real.pi*winding c := by
  rw [winding,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]

theorem integral_winding (hf : c.IsNormalFEF) : ∃ n : ℤ, winding c = n := by
  obtain ⟨n,e⟩ := (profile c (le_refl 0)).curvature_turns_integer
  have eq : K c = (n:ℝ) * (2*Real.pi) := (c.nash_closed_turn_at hf (le_refl 0)).symm.trans e
  exact ⟨n,by rw [winding,eq,mul_div_cancel_right₀ _ (by positivity : 2*Real.pi ≠ 0)]⟩

theorem winding_size (hf : c.IsNormalFEF) (hn : K c ≠ 0) :
    1 ≤ winding c ^ 2 := by
  obtain ⟨n,e⟩ := integral_winding c hf
  have h : n ≠ 0 := by
    intro he
    exact hn (by rw [winding_turn c,e,he,Int.cast_zero,mul_zero])
  rw [e]
  have a : (1:ℤ) ≤ n^2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero h)
  exact_mod_cast a

theorem over_minimum : K c^2 < wall c :=
  lt_add_of_pos_right _ (allowance_pos _)

theorem basin (hf : c.IsNormalFEF) (hn : K c ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (hv : U c s ≤ wall c) : Tendsto (U c) atTop (𝓝 (K c^2)) := by
  let g := c.rescaled 1 s one_pos hs
  have init : 2*g.normalizedProduct 0 ≤ (2*Real.pi*winding c)^2 + allowance (winding c) := by
    rw [show g.normalizedProduct 0 = c.normalizedProduct s from c.offset_product hs,
      ←winding_turn c]
    exact hv
  have a := (g.deficit_asymptotics (c.rescaled_isNormalFEF hf _ _ _ _) (winding_size c hf hn)
    ((c.offset_turn hf hs).trans (winding_turn c)) init).2.1
  rw [←winding_turn c] at a
  have b := a.add_const (K c^2)
  rw [zero_add] at b
  have v : Tendsto (fun t : ℝ => t-s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
  apply (b.comp v).congr
  intro t
  change 2*g.normalizedProduct (t-s)-K c^2+K c^2 = U c t
  rw [sub_add_cancel,U]
  dsimp only [g,ForwardImmersion.normalizedProduct]
  rw [c.rescaled_energy,c.rescaled_length]
  simp

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def InBasin : Prop := K c ≠ 0 ∧ ∃ t ≥ 0, U c t ≤ wall c

/-- The only hypothesis here, apart from nonzero winding, is a strict
upper bound on the eventual coefficient of the bending energy. -/
def Light : Prop := K c ≠ 0 ∧ ∃ a < wall c ^ 2, ∀ᶠ t in atTop, energyScale c t ≤ a
def Minimal : Prop := Tendsto (U c) atTop (𝓝 (K c^2))

theorem energy_limit (hf : c.IsNormalFEF) (hu : Minimal c) :
    Tendsto (energyScale c) atTop (𝓝 (K c^4)) := by
  have hn := turn_ne c hu
  have h := tendsto_const_nhds.div (a:=(2:ℝ)) (clock_limit c hf hu) (by positivity)
  rw [show 2/(2/K c^4) = K c^4 by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have he := c.energy_pos ht.le
  change 2/(lower c t/t) = _
  rw [lower_id c ht.le,energyScale]
  field_simp
  ring

theorem energy_basin (hf : c.IsNormalFEF) (h : Light c) : InBasin c := by
  obtain ⟨hn,a,ha,h⟩ := h
  have hw : 0 < wall c := lt_of_le_of_lt (sq_nonneg _) (over_minimum c)
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha (pow_pos hw 2))
  have b0 : 0 < b := (le_max_right _ _).trans_lt hb
  have hb1 := (Real.sqrt_lt b0.le hw.le).mpr hb'
  have h2 : ∀ᶠ t in atTop, energyScale c t ≤ (Real.sqrt b)^2 := by
    rw [Real.sq_sqrt b0.le]
    exact h.mono fun _ ht => ht.trans ((le_max_left _ _).trans hb.le)
  obtain ⟨t,ht,hv⟩ := ((eventually_ge_atTop 0).and
    (tail_product c hf (Real.sqrt_pos.mpr b0) hb1 h2)).exists
  exact ⟨hn,t,ht,hv.le⟩

theorem basin_minimal (hf : c.IsNormalFEF) (h : InBasin c) : Minimal c := by
  obtain ⟨hn,t,ht,h⟩ := h
  exact basin c hf hn ht h

theorem wall_gap : K c^4 < wall c ^ 2 := by
  simpa only [←pow_mul] using
    (pow_lt_pow_left₀ (over_minimum c) (sq_nonneg _) (by norm_num : (2:ℕ) ≠ 0))

theorem energy_iff (hf : c.IsNormalFEF) :
    Minimal c ↔ Tendsto (energyScale c) atTop (𝓝 (K c^4)) := by
  refine ⟨energy_limit c hf,fun he => ?_⟩
  have hn : K c ≠ 0 := by
    intro h
    rw [h] at he
    have e : (0:ℝ)^4 < (4*Real.pi^2)^2/2 := by norm_num; positivity
    have e' : (4*Real.pi^2)^2/2 < (4*Real.pi^2)^2 := by
      linarith only [show 0 < (4*Real.pi^2)^2 by positivity]
    exact (critical c hf _ e') ((he.eventually_le_const e).mono fun _ h => not_lt.mpr h)
  obtain ⟨a,b,d⟩ := exists_between (wall_gap c)
  exact basin_minimal c hf (energy_basin c hf ⟨hn,a,d,he.eventually_le_const b⟩)

theorem light_iff (hf : c.IsNormalFEF) : Minimal c ↔ Light c := by
  refine ⟨fun hu => ?_,fun h => basin_minimal c hf (energy_basin c hf h)⟩
  obtain ⟨a,b,d⟩ := exists_between (wall_gap c)
  exact ⟨turn_ne c hu,a,d,(energy_limit c hf hu).eventually_le_const b⟩

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Dynamics.model_deriv
#print axioms LengthGrowth.Threshold.Dynamics.below
#print axioms LengthGrowth.Threshold.Dynamics.speed
#print axioms LengthGrowth.Threshold.Dynamics.scale_transfer
#print axioms LengthGrowth.Threshold.Dynamics.tail_product
#print axioms LengthGrowth.Threshold.Dynamics.sharp_limsup
#print axioms LengthGrowth.Threshold.Dynamics.critical
#print axioms LengthGrowth.Threshold.Dynamics.basin
#print axioms LengthGrowth.Threshold.Dynamics.winding_size
#print axioms LengthGrowth.Threshold.Dynamics.energy_iff
#print axioms LengthGrowth.Threshold.Dynamics.light_iff
