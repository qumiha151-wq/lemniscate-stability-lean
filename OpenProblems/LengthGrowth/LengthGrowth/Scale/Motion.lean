import LengthGrowth.Scale.Peak
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The moving arclength lift, its derivatives and energy identity. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem param_pos {f df : ℝ → ℝ → E} {S t a b : ℝ}
    (ht : t ∈ Ioo 0 S) (cf : Joint f) (cd : Joint df)
    (d : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => f r q) (df u q) u)
    (hab : a ≤ b) :
    HasDerivAt (fun u => ∫ q in a..b, f u q) (∫ q in a..b, df t q) t := by
  have hf (u : ℝ) : Continuous (f u) := cf.comp (continuous_const.prodMk continuous_id)
  have hd (u : ℝ) : Continuous (df u) := cd.comp (continuous_const.prodMk continuous_id)
  let R := Icc (t/2) ((t+S)/2)
  have hn : R ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht.1]) (by linarith only [ht.2])
  have sub : R ⊆ Ioo 0 S := fun u hu =>
    ⟨lt_of_lt_of_le (half_pos ht.1) hu.1,lt_of_le_of_lt hu.2 (by linarith only [ht.2])⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (R ×ˢ Icc a b)).exists_bound_of_continuousOn cd.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := f) (F' := df) (bound := fun _ => C) hn
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (hf t).integrableOn_Ioc
    (hd t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq u hu =>
      hC (u,q) ⟨hu,hq.1.le,hq.2⟩) (continuous_const (y := C)).integrableOn_Ioc
    (ae_of_all _ fun q u hu => d u (sub hu) q)).2
  simp only [intervalIntegral.integral_of_le hab]
  exact h

theorem param {f df : ℝ → ℝ → E} {S t : ℝ}
    (ht : t ∈ Ioo 0 S) (cf : Joint f) (cd : Joint df)
    (d : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => f r q) (df u q) u) (a b : ℝ) :
    HasDerivAt (fun u => ∫ q in a..b, f u q) (∫ q in a..b, df t q) t := by
  rcases le_total a b with h|h
  · exact param_pos ht cf cd d h
  · have e : (fun u => ∫ q in a..b, f u q) = -(fun u => ∫ q in b..a, f u q) := by
      funext u
      exact intervalIntegral.integral_symm _ _
    rw [e,intervalIntegral.integral_symm]
    exact (param_pos ht cf cd d h).neg

variable [CompleteSpace E]

/-- Recover a mixed derivative from the derivative of the spatial
primitive. No commutation of partial derivatives is assumed. -/
theorem mixed_partial {X Xq Xt Xqt : ℝ → ℝ → E} {S t : ℝ} (ht : t ∈ Ioo 0 S)
    (cq : Joint Xq) (cqt : Joint Xqt)
    (dq : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (X u) (Xq u q) q)
    (dt : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => X r q) (Xt u q) u)
    (dqt : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => Xq r q) (Xqt u q) u)
    (q : ℝ) : HasDerivAt (Xt t) (Xqt t q) q := by
  have c1 (u : ℝ) : Continuous (Xq u) := cq.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous (Xqt t) := cqt.comp (continuous_const.prodMk continuous_id)
  have e : Xt t = fun y => (∫ v in (0:ℝ)..y, Xqt t v)+Xt t 0 := by
    funext y
    have b := param ht cq cqt dqt 0 y
    have d : HasDerivAt (fun u => X u y - X u 0) (∫ v in (0:ℝ)..y, Xqt t v) t := by
      apply b.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => dq u hu s) ((c1 u).intervalIntegrable ..)).symm
    have a := ((dt t ht y).sub (dt t ht 0)).unique d
    exact (sub_eq_iff_eq_add.mp a)
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (c2.intervalIntegrable ..)
    (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt).add_const _

end

section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem end_piece {L : ℝ → ℝ} {f : ℝ → ℝ → G} {t v : ℝ}
    (cf : Joint f) (cl : Continuous L) (dl : HasDerivAt L v t) :
    HasDerivAt (fun u => ∫ x in L t..L u, f u x) (v • f t (L t)) t := by
  let g := fun u => ∫ x in (0:ℝ)..1, f u ((L u-L t)*x+L t)
  have cg : Continuous g :=
    c_int (f:=fun u x => f u ((L u-L t)*x+L t))
      (cf.comp (continuous_fst.prodMk ((((cl.comp continuous_fst).sub
        continuous_const).mul continuous_snd).add continuous_const))) _ _
  have z : g t = f t (L t) := by simp [g]
  have eq (u : ℝ) : (L u-L t) • g u = ∫ x in L t..L u, f u x := by
    by_cases e : L u-L t = 0
    · unfold g
      rw [sub_eq_zero.mp e]
      simp
    unfold g
    rw [intervalIntegral.integral_comp_mul_add (f u) e,smul_smul,mul_inv_cancel₀ e,
      one_smul,mul_zero,zero_add,mul_one,sub_add_cancel]
  rw [← z,hasDerivAt_iff_tendsto_slope]
  apply ((hasDerivAt_iff_tendsto_slope.mp dl).smul
    ((cg.continuousAt (x:=t)).tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards with u
  rw [slope_def_module,slope_def_module]
  dsimp
  rw [intervalIntegral.integral_same,sub_zero,← eq,smul_smul]

theorem moving {L : ℝ → ℝ} {f df : ℝ → ℝ → G} {S t v : ℝ}
    (ht : t ∈ Ioo 0 S) (cl : Continuous L) (dl : HasDerivAt L v t)
    (cf : Joint f) (cd : Joint df)
    (d : ∀ u ∈ Ioo 0 S, ∀ x, HasDerivAt (fun s => f s x) (df u x) u) :
    HasDerivAt (fun u => ∫ x in (0:ℝ)..L u, f u x)
      ((∫ x in (0:ℝ)..L t, df t x) + v • f t (L t)) t := by
  apply ((param ht cf cd d 0 (L t)).add (end_piece cf cl dl)).congr_of_eventuallyEq
  filter_upwards with u
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((right cf u).intervalIntegrable ..) ((right cf u).intervalIntegrable ..)).symm

theorem trace {L : ℝ → ℝ} {f g : ℝ → ℝ → G} {S t v : ℝ}
    (ht : t ∈ Ioo 0 S) (cl : Continuous L) (dl : HasDerivAt L v t)
    (cg : Joint g) (d : ∀ u ∈ Ioo 0 S, ∀ s, HasDerivAt (f u) (g u s) s)
    {w : G} (df : HasDerivAt (fun u => f u (L t)) w t) :
    HasDerivAt (fun u => f u (L u)) (w + v • g t (L t)) t := by
  apply (df.add (end_piece cg cl dl)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d u hu s)
    ((right cg u).intervalIntegrable ..)]
  abel

end

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinates on the arclength lift. The frame can slip at the origin.
The final three fields are derivative witnesses with no prescribed values. -/
structure Motion (V : Type*) where
  p : ℝ → Arc V
  L : ℝ → ℝ
  Lt : ℝ → ℝ
  vs : ℝ → ℝ → ℝ
  Tt : ℝ → ℝ → V
  Kt : ℝ → ℝ → V

namespace Motion
variable (m : Motion V)
def E (t : ℝ) := (m.p t).energy (m.L t)
def D (t : ℝ) := (m.p t).diss (m.L t)
def e (t : ℝ) := (m.p t).e
def d (t : ℝ) := (m.p t).d
def en (t x : ℝ) := ⟪(m.p t).K x,m.Kt t x⟫
def Rt (t x : ℝ) := biv (m.Kt t x) ((m.p t).T x) + biv ((m.p t).K x) (m.Tt t x)
end Motion

/-- Regular free elastic flow in arclength coordinates.
Partial time derivatives are at a fixed arclength coordinate. All
continuous fields can be extended constantly off the time interval.
Only the position has a prescribed velocity. -/
structure Flow (m : Motion V) (S : ℝ) : Prop where
  dur : 0 < S
  slice : ∀ t ∈ Icc 0 S, Curve (m.p t) (m.L t)
  cl : Continuous m.L
  l : ∀ t ∈ Ioo 0 S, HasDerivAt m.L (m.Lt t) t
  cX : Joint (fun t => (m.p t).X)
  cT : Joint (fun t => (m.p t).T)
  cK : Joint (fun t => (m.p t).K)
  cW : Joint (fun t => (m.p t).W)
  cF : Joint (fun t => (m.p t).F)
  cF₁ : Joint (fun t => (m.p t).F₁)
  cF₂ : Joint (fun t => (m.p t).F₂)
  cv : Joint (fun t => (m.p t).v)
  ctT : Joint m.Tt
  ctK : Joint m.Kt
  sv : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (m.p t).v (m.vs t x) x
  tT : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun s => (m.p s).T x) (m.Tt t x) t
  tK : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun s => (m.p s).K x) (m.Kt t x) t
  eq : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun s => (m.p s).X x) ((m.p t).Xv x) t

namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem t0 : Curve (m.p 0) (m.L 0) := h.slice 0 ⟨le_rfl,h.dur.le⟩

theorem active {t : ℝ} (ht : t ∈ Ioo 0 S) : Curve (m.p t) (m.L t) :=
  h.slice _ (Ioo_subset_Icc_self ht)

theorem ce : Joint m.e := (h.cK.norm.pow 2).div_const _
theorem cd : Joint m.d := h.cF.norm.pow 2
theorem cE : Continuous m.E :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f:=m.e) h.ce h.cl
theorem cD : Continuous m.D :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f:=m.d) h.cd h.cl
theorem cEn : Joint m.en := h.cK.inner h.ctK
theorem cR : Joint (fun t => (m.p t).R) := c_biv h.cK h.cT
theorem cRt : Joint m.Rt := (c_biv h.ctK h.cT).add (c_biv h.cK h.ctT)
theorem cKs : Joint (fun t => (m.p t).Ks) := h.cW.sub ((h.ce.const_mul _).smul h.cT)
theorem cφ : Joint (fun t => (m.p t).flux) := (h.cW.inner h.cF).sub (h.cK.inner h.cF₁)
theorem cτ : Joint (fun t => (m.p t).torque) := c_biv h.cW h.cT
theorem cSpeed : Joint (fun t => (m.p t).speed) := h.cK.inner h.cF
theorem cXv : Joint (fun t => (m.p t).Xv) := (h.cv.smul h.cT).sub h.cF

theorem et (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (fun s => m.e s x) (m.en t x) t := by
  apply ((h.tK t ht x).norm_sq.div_const 2).congr_deriv
  unfold Motion.en
  ring

theorem Rt (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (fun s => (m.p s).R x) (m.Rt t x) t :=
  d_biv (h.tK _ ht x) (h.tT _ ht x)

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable [CompleteSpace V] {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem Xv_s {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (m.p t).Xv (m.Tt t x) x :=
  mixed_partial (X:=fun t => (m.p t).X) (Xq:=fun t => (m.p t).T)
    (Xt:=fun t => (m.p t).Xv) ht h.cT h.ctT
    (fun _ g => (h.active g).Xs) h.eq h.tT x

theorem Tt_s {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (m.Tt t) (m.Kt t x) x :=
  mixed_partial (X:=fun t => (m.p t).T) (Xq:=fun t => (m.p t).K)
    ht h.cK h.ctK (fun _ g => (h.active g).Ts) h.tT h.tK x

theorem tangent {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    m.Tt t x = ((m.p t).v x • (m.p t).K x + m.vs t x • (m.p t).T x) - (m.p t).F₁ x :=
  (h.Xv_s ht x).unique (((h.sv t ht x).smul
    ((h.active ht).Ts x)).sub ((h.active ht).Fs x))

theorem slack {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    m.vs t x = -(m.p t).speed x := by
  have u : HasDerivAt (fun s => ‖(m.p s).T x‖^2) (0:ℝ) t := by
    apply (hasDerivAt_const (x:=t) ((1:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [(h.active hs).unit]
  have q := (h.tT _ ht x).norm_sq.unique u
  have a := h.active ht
  rw [h.tangent ht,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,a.normal,real_inner_self_eq_norm_sq,a.unit,a.F₁_dot] at q
  linarith only [q]

theorem v_s {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (m.p t).v (-(m.p t).speed x) x := by
  rw [← h.slack ht]
  exact h.sv t ht x

theorem jump {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    (m.p t).v (x+m.L t) = (m.p t).v x - m.Lt t := by
  have a := h.active ht
  have l : HasDerivAt (fun s => x+m.L s) (m.Lt t) t := (h.l t ht).const_add x
  have q := trace (f:=fun u => (m.p u).X) (g:=fun u => (m.p u).T) ht
    (h.cl.const_add x) l h.cT (fun _ j => (h.active j).Xs)
    (h.eq _ ht (x+m.L t))
  have w := (h.eq _ ht x).unique (q.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact ((h.active hu).close x).symm))
  change (m.p t).Xv x = (m.p t).Xv (x+m.L t) + m.Lt t • (m.p t).T (x+m.L t) at w
  unfold Arc.Xv at w
  rw [a.pT,a.pF] at w
  have g := congrArg (fun z => ⟪z,(m.p t).T x⟫) w
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    a.unit] at g
  linarith only [g]

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable [CompleteSpace V] {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem curvature {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    let p := m.p t
    m.Kt t x = (p.v x • p.Ks x + (-p.speed x) • p.K x) +
      ((-p.speed x) • p.K x + (-(⟪p.K x,p.F₁ x⟫+⟪p.Ks x,p.F x⟫)) • p.T x) - p.F₂ x := by
  let p := m.p t
  have w : m.Tt t = fun y => p.v y • p.K y + (-(p.speed y)) • p.T y - p.F₁ y := by
    funext y
    rw [h.tangent ht,h.slack ht]
  have r := h.Tt_s ht x
  rw [w] at r
  have a := h.active ht
  exact r.unique ((((h.v_s ht x).smul (a.Ks x)).add
    ((a.dSpeed x).neg.smul (a.Ts x))).sub (a.Fss x))

theorem bending_time {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    let p := m.p t
    m.en t x = p.v x*p.es x-4*p.e x*p.speed x-⟪p.K x,p.F₂ x⟫ := by
  have z := (h.active ht).normal x
  rw [real_inner_comm] at z
  rw [Motion.en,h.curvature ht]
  dsimp
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,z,Arc.e,Arc.es]
  ring

theorem local_law {t : ℝ} (ht : t ∈ Ioo 0 S) (x : ℝ) :
    HasDerivAt (fun y => (m.p t).flux y + (m.p t).v y*(m.p t).e y)
      (m.en t x+(m.p t).d x) x := by
  have a := h.active ht
  apply ((a.flux_s x).add ((h.v_s ht x).mul (a.es x))).congr_deriv
  rw [h.bending_time ht,a.F₁_dot]
  ring

theorem dissipation (t : ℝ) (ht : t ∈ Ioo 0 S) : HasDerivAt m.E (-m.D t) t := by
  apply (moving ht h.cl (h.l t ht) h.ce h.cEn h.et).congr_deriv
  have a := h.active ht
  have k : Continuous (m.en t) := right h.cEn t
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=m.L t)
    (fun x _ => h.local_law ht x) ((k.add a.cd).intervalIntegrable ..)
  have q : (m.p t).flux (m.L t) = (m.p t).flux 0 := by simpa using a.pφ 0
  have u : (m.p t).e (m.L t) = (m.p t).e 0 := by simpa using a.pe 0
  have v : (m.p t).v (m.L t) = (m.p t).v 0-m.Lt t := by simpa using h.jump ht 0
  rw [intervalIntegral.integral_add (k.intervalIntegrable ..) (a.cd.intervalIntegrable ..),
    q,u,v] at d
  unfold Motion.D Arc.diss Motion.e
  rw [smul_eq_mul,u]
  linarith only [d]

theorem total {t : ℝ} (ht : t ∈ Icc 0 S) :
    m.E t + (∫ s in (0:ℝ)..t, m.D s) = m.E 0 := by
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    h.cE.continuousOn (f':=fun s => -m.D s)
    (fun s hs => h.dissipation s ⟨hs.1,hs.2.trans_le ht.2⟩)
    (h.cD.neg.intervalIntegrable ..)
  rw [intervalIntegral.integral_neg] at d
  linarith only [d]
end Flow

end

end LengthGrowth.Scale
