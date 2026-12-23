import Migration.Carrier.WaveFlow.ExchangePartial

/-! # Spatial operations, amplitude bounds and continuity up to the terminal time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction

abbrev Space := Point × ℝ
abbrev Fn := Space → ℝ → ℝ

structure Box where
  K : Set ℝ
  δ : ℝ
  compact : IsCompact K
  pos : 0 < δ

def Box.inside (b : Box) (z : Space) : Prop :=
  |z.1.1| < b.δ ∧ |z.1.2.1| < 1 ∧ z.1.2.2 ∈ interior b.K

theorem Box.near {b : Box} {z : Space} (h : b.inside z) :
    ∀ᶠ w in 𝓝 z, b.inside w := by
  have a : Continuous (fun y : Space => |y.1.1|) := continuous_fst.fst.abs
  have d : Continuous (fun y : Space => |y.1.2.1|) := continuous_fst.snd.fst.abs
  have c : Continuous (fun y : Space => y.1.2.2) := continuous_fst.snd.snd
  exact (a.continuousAt.eventually (gt_mem_nhds h.1)).and
    ((d.continuousAt.eventually (gt_mem_nhds h.2.1)).and
      (c.continuousAt.eventually (isOpen_interior.eventually_mem h.2.2)))

inductive Axis | fast | slow | step

namespace Axis

def coord : Axis → Space → ℝ
  | fast => fun z => z.2
  | slow => fun z => z.1.2.2
  | step => fun z => z.1.2.1

def move : Axis → Space → ℝ → Space
  | fast => fun z x => (z.1,x)
  | slow => fun z q => ((z.1.1,z.1.2.1,q),z.2)
  | step => fun z h => ((z.1.1,h,z.1.2.2),z.2)

theorem center (a : Axis) (z : Space) : a.move z (a.coord z) = z := by
  cases a <;> rfl

theorem shift (a : Axis) (z : Space) (v : ℝ) :
    a.coord (a.move z v) = v ∧ a.move (a.move z v) = a.move z := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem continuous (a : Axis) (z : Space) : Continuous (a.move z) := by
  cases a <;> simp only [move] <;> fun_prop

theorem near (a : Axis) {b : Box} {z : Space} (e : b.inside z) :
    ∀ᶠ y in 𝓝 (a.coord z), b.inside (a.move z y) := by
  apply (a.continuous z).continuousAt.eventually (p:=b.inside)
  rw [a.center]
  exact Box.near e

def diff (a : Axis) (F : Fn) : Fn := fun z r =>
  deriv (fun y => F (a.move z y) r) (a.coord z)

end Axis

def atom (j : ℕ) (F : Field) : Fn := fun z r => jet j (-r) z.2 (F z.1)

def scale (c : Point → ℝ) (f : Fn) : Fn := fun z r => c z.1 * f z r

def invSq (f : Fn) : Fn := fun z r => (1+f z r^2)⁻¹ - 1

def freeze (f : Fn) : Fn := fun z => f (Axis.step.move z 0)

def Same (b : Box) (f g : Fn) : Prop := ∀ z, b.inside z → ∀ r : ℝ, r≤0 → f z r = g z r

/-- Every term vanishes at zero amplitude. No spatial frequencies are truncated. -/
inductive Basic (b : Box) : Fn → Prop
  | wave (j : ℕ) {F : Field} (d : Small b.K b.δ F) : Basic b (atom j F)
  | add {f g : Fn} (a : Basic b f) (d : Basic b g) : Basic b (f+g)
  | mul {f g : Fn} (a : Basic b f) (d : Basic b g) : Basic b (f*g)
  | scale {c : Point → ℝ} {f : Fn} (d : ContDiff ℝ ∞ c) (a : Basic b f) :
      Basic b (Time.scale c f)
  | invSq {f : Fn} (a : Basic b f) : Basic b (Time.invSq f)
  | congr {f g : Fn} (a : Basic b f) (d : Same b f g) : Basic b g

end Time
end Slow

end

/-! ## Preservation of the amplitude factor and decay under all nonlinear operations -/

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

theorem Box.at_zero (e : b.inside z) : b.inside (Axis.step.move z 0) :=
  ⟨e.1,by simp [move],e.2.2⟩

theorem Box.smooth {F : Field} (e : b.inside z) (h : Small b.K b.δ F) :
    ContDiffAt ℝ ∞ F z.1 :=
  h.smooth _ e.1.le _ e.2.1.le _ (interior_subset e.2.2)

theorem inv_le (a : ℝ) : |(1+a^2)⁻¹-1| ≤ |a| := by
  have h : 0<1+a^2 := by positivity
  rw [show (1+a^2)⁻¹-1 = -(a^2)/(1+a^2) by field_simp; ring,
    abs_div,abs_neg,abs_of_pos h,abs_of_nonneg (sq_nonneg _),←sq_abs a]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (abs_nonneg a) (sq_nonneg (|a|-1)),sq_abs a]

theorem Basic.bound (a : Basic b f) :
    ∃ C : ℝ, 0<C ∧ ∀ z, b.inside z → ∀ r : ℝ, r≤0 →
      |f z r| ≤ C * |z.1.1| * decayFactor r := by
  induction a with
  | wave j d =>
    obtain ⟨C,c,h⟩ := d.bound b.compact b.pos
    refine ⟨j.factorial*C,by positivity,fun z e r hr => ?_⟩
    have i := h _ e.1.le _ e.2.1.le _ (interior_subset e.2.2)
    apply (jet_bound j (-r) z.2 _).trans
    rw [fall_eq (neg_nonneg.mpr hr),neg_neg]
    apply (mul_le_mul_of_nonneg_left i (by positivity : 0≤Real.exp (r/2)*j.factorial)).trans_eq
    unfold decayFactor
    ring
  | add _ _ ih ik =>
    obtain ⟨C,c,i⟩ := ih
    obtain ⟨D,d,j⟩ := ik
    refine ⟨C+D,by positivity,fun z e r hr => ?_⟩
    exact (abs_add_le ..).trans ((add_le_add (i z e r hr) (j z e r hr)).trans_eq (by ring))
  | mul _ _ ih ik =>
    obtain ⟨C,c,i⟩ := ih
    obtain ⟨D,d,j⟩ := ik
    have p := b.pos
    refine ⟨C*D*b.δ,by positivity,fun z e r hr => ?_⟩
    have u : decayFactor r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h := (i z e r hr).trans ((mul_le_of_le_one_right (by positivity) u).trans
      (mul_le_mul_of_nonneg_left e.1.le c.le))
    simp only [Pi.mul_apply,abs_mul]
    apply (mul_le_mul h (j z e r hr) (abs_nonneg _) (by positivity)).trans_eq
    ring
  | @scale c f d _ ih =>
    obtain ⟨C,u,i⟩ := ih
    obtain ⟨D,j⟩ := (isCompact_Icc.prod (isCompact_Icc.prod b.compact)).exists_bound_of_continuousOn
      (d.continuous.continuousOn (s:=Icc (-b.δ) b.δ ×ˢ Icc (-1) 1 ×ˢ b.K))
    refine ⟨max D 1*C,by positivity,fun z e r hr => ?_⟩
    have h := j z.1 ⟨abs_le.mp e.1.le,abs_le.mp e.2.1.le,interior_subset e.2.2⟩
    rw [Real.norm_eq_abs] at h
    rw [Time.scale,abs_mul]
    apply (mul_le_mul (h.trans (le_max_left D 1)) (i z e r hr)
      (abs_nonneg _) (by positivity)).trans_eq
    ring
  | invSq _ ih =>
    obtain ⟨C,c,u⟩ := ih
    exact ⟨C,c,fun z e r hr => (inv_le _).trans (u z e r hr)⟩
  | congr _ e ih =>
    obtain ⟨C,c,u⟩ := ih
    exact ⟨C,c,fun z i r hr => by rw [←e z i r hr]; exact u z i r hr⟩

end Time
end Slow

end

/-! ## Joint limits of profiles and one-sided continuity at the terminal time -/

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

theorem moving_jet {E : Type} {L : Filter E} {w : E → Waves} {v : Waves}
    {s y : E → ℝ} {t x : ℝ}
    (d : Tendsto w L (𝓝 v)) (a : Tendsto s L (𝓝 t)) (k : Tendsto y L (𝓝 x)) (j : ℕ) :
    Tendsto (fun u => jet j (s u) (y u) (w u)) L (𝓝 (jet j t x v)) := by
  have i := (read_cont j v).continuousAt.tendsto.comp (a.prodMk_nhds k)
  have m := Complex.continuous_re.continuousAt.tendsto.comp i
  simp only [Function.comp_def] at m
  have e : Tendsto (fun u => jet j (s u) (y u) (w u - v)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have g := ((fall_cont.continuousAt.tendsto.comp a).mul_const
      (j.factorial:ℝ)).mul (tendsto_iff_norm_sub_tendsto_zero.mp d)
    rw [mul_zero] at g
    apply squeeze_zero (fun _ => norm_nonneg _) _ g
    intro u
    rw [Real.norm_eq_abs]
    exact jet_bound ..
  have c : Tendsto (fun u => jet j (s u) (y u) v) L (𝓝 (jet j t x v)) := m
  simpa only [map_sub,sub_add_cancel,zero_add] using e.add c

theorem Basic.limit {E : Type} {L : Filter E} {w : E → Space} {s : E → ℝ}
    (a : Basic b f) (e : b.inside z) (hr : r≤0)
    (d : Tendsto w L (𝓝 z)) (k : Tendsto s L (𝓝 r)) (u : ∀ᶠ i in L, s i ≤ 0) :
    Tendsto (fun i => f (w i) (s i)) L (𝓝 (f z r)) := by
  induction a with
  | wave j h => exact moving_jet ((Box.smooth e h).continuousAt.tendsto.comp d.fst_nhds) k.neg d.snd_nhds j
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | scale h _ i => exact (h.continuous.continuousAt.tendsto.comp d.fst_nhds).mul i
  | @invSq f _ i => exact (((tendsto_const_nhds (x:=(1:ℝ))).add (i.pow 2)).inv₀
      (by positivity)).sub_const 1
  | congr _ h i =>
    rw [←h z e r hr]
    exact i.congr' ((d.eventually (Box.near e)).and u |>.mono fun t y => h _ y.1 _ y.2)

theorem Basic.past (a : Basic b f) (e : b.inside z) (hr : r≤0) :
    ContinuousWithinAt (f z) (Iic 0) r :=
  a.limit e hr tendsto_const_nhds nhdsWithin_le_nhds self_mem_nhdsWithin

theorem Basic.joint (a : Basic b f) (e : b.inside z) (hr : r<0) (i : Axis) :
    ContinuousAt (fun y : ℝ × ℝ => f (i.move z y.2) y.1) (r,i.coord z) := by
  have c := (i.continuous z).comp (continuous_snd (X:=ℝ))
  have d : Tendsto (fun y : ℝ × ℝ => i.move z y.2) (𝓝 (r,i.coord z)) (𝓝 z) := by
    simpa only [Function.comp_def,Axis.center] using c.tendsto (r,i.coord z)
  rw [ContinuousAt,i.center]
  exact a.limit e hr.le d continuousAt_fst (continuousAt_fst.eventually (ge_mem_nhds hr))

end Time
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Axis.near
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.limit
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.joint
