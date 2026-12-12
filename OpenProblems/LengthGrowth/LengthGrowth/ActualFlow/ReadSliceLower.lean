import LengthGrowth.ActualFlow.ReadLower

/-! Continuity of all the lower order expressions on a single spatial
slice. The continuous representatives agree on the open interval. This
does not impose classical second derivatives at the two endpoints. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Quarter

set_option maxHeartbeats 750000

structure SliceTwo (L : ℝ) (v : ℝ → ℝ) : Prop where
  one : ReadOne (fun _ => v)
  two : ∃ q : ℝ → ℝ, Continuous q ∧ ∀ x ∈ Ioo 0 L, HasDerivAt (deriv v) (q x) x

variable {L m : ℝ} {v u : ℝ → ℝ} {J : Fin 5 → ℝ → ℝ}

theorem ReadSlice.two (h : ReadSlice L J) : SliceTwo L (J 0) := by
  have e : deriv (J 0) = J 1 := funext fun x => (h.d₀ x).deriv
  refine ⟨⟨h.c₀.comp continuous_snd, ?_, fun _ x => (h.d₀ x).differentiableAt⟩,
    J 2,h.c₂,?_⟩
  · rw [e]
    exact h.c₁.comp continuous_snd
  · rw [e]
    exact h.d₁

namespace SliceTwo

private theorem fixed {f : ℝ → ℝ} (h : Continuous (fun p : ℝ × ℝ => f p.2)) :
    Continuous f := h.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id')

theorem smooth (L : ℝ) (hv : ContDiff ℝ 2 v) : SliceTwo L v := by
  have h₁ : ContDiff ℝ 1 (deriv v) := hv.deriv'
  exact ⟨⟨hv.continuous.comp continuous_snd, h₁.continuous.comp continuous_snd,
    fun _ => hv.differentiable (by norm_num)⟩, deriv (deriv v),
    h₁.continuous_deriv (by norm_num), fun x _ =>
      (h₁.differentiable (by norm_num) x).hasDerivAt⟩

theorem add (h : SliceTwo L u) (k : SliceTwo L v) : SliceTwo L (u+v) := by
  obtain ⟨p,hp,dp⟩ := h.two
  obtain ⟨q,hq,dq⟩ := k.two
  have e : deriv (u+v) = deriv u + deriv v := funext fun x =>
    ((h.one.diff 0 x).hasDerivAt.add (k.one.diff 0 x).hasDerivAt).deriv
  refine ⟨h.one.add k.one,p+q,hp.add hq,?_⟩
  rw [e]
  exact fun x hx => (dp x hx).add (dq x hx)

theorem dilate (h : SliceTwo L v) (hm : 0 < m) : SliceTwo (m*L) (physical m v) := by
  obtain ⟨q,hq,dq⟩ := h.two
  have e : deriv (physical m v) = fun y => deriv v (y/m)/m := by
    funext y
    have hd := scaled_deriv hm v (y/m)
    rwa [mul_div_cancel₀ _ hm.ne'] at hd
  refine ⟨h.one.dilate continuous_const (fun _ => hm), fun y => (q (y/m)*(1/m))/m,
    ((hq.comp (continuous_id'.div_const m)).mul continuous_const).div_const _,?_⟩
  intro x hx
  have hx' : x/m ∈ Ioo 0 L :=
    ⟨div_pos hx.1 hm, (div_lt_iff₀ hm).mpr (hx.2.trans_eq (mul_comm _ _))⟩
  rw [e]
  exact ((dq _ hx').comp x ((hasDerivAt_id' x).div_const m)).div_const m

theorem lower (h : SliceTwo L v) (a : Profile) :
    ∃ f : ℝ → ℝ, Continuous f ∧ EqOn (readLinear a.k v) f (Ioo 0 L) := by
  obtain ⟨q,hq,dq⟩ := h.two
  let f (x : ℝ) :=
    -(5/2) * (a.k x)^2 * q x +
    (G a.k x - 6 * a.k x * deriv a.k x) * deriv v x +
    (1/2 - 5 * a.k x * deriv (deriv a.k) x - 3 * (deriv a.k x)^2 -
      5/2 * (a.k x)^4) * v x + Quarter.variation a.k v x * deriv a.k x
  have k := a.smooth.1.continuous
  have p : Continuous (deriv a.k) := fixed (ReadOne.profile a).slope
  have c := read_second_cont a
  have u₀ : Continuous v := fixed h.one.value
  have u₁ : Continuous (deriv v) := fixed h.one.slope
  have y : Continuous (Quarter.variation a.k v) := fixed (h.one.vary a)
  have z : Continuous (G a.k) := fixed (ReadOne.profile a).velocity
  refine ⟨f,?_,?_⟩
  · exact ((((continuous_const.mul (k.pow 2)).mul hq).add
      ((z.sub ((continuous_const.mul k).mul p)).mul u₁)).add
      ((((continuous_const.sub ((continuous_const.mul k).mul c)).sub
        (continuous_const.mul (p.pow 2))).sub (continuous_const.mul (k.pow 4))).mul u₀)).add
        (y.mul p)
  · intro x hx
    simp only [f,readLinear,linearized,iteratedDeriv_succ,iteratedDeriv_zero,(dq x hx).deriv]
    ring

theorem far (h : SliceTwo L v) (ω : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ EqOn (readFar ω v) f (Ioo 0 L) := by
  obtain ⟨q,hq,dq⟩ := h.two
  refine ⟨fun x => -(5/2)*q x - 2*v x - ω*deriv v x,
    ((continuous_const.mul hq).sub (continuous_const.mul (fixed (f := v) h.one.value))).sub
      (continuous_const.mul (fixed (f := deriv v) h.one.slope)),?_⟩
  intro x hx
  simp only [readFar,farOperator,iteratedDeriv_succ,iteratedDeriv_zero,(dq x hx).deriv]
  ring

theorem remainder (h : SliceTwo L v) (a : Profile) :
    ∃ f : ℝ → ℝ, Continuous f ∧ EqOn (bNonlin a.k v) f (Ioo 0 L) := by
  obtain ⟨q,hq,dq⟩ := h.two
  let f (x : ℝ) := localQuadratic (a.k x) (deriv a.k x) (deriv (deriv a.k) x)
    (v x) (deriv v x) (q x) +
    Quarter.variation a.k v x * deriv v x + gNonlin a.k v x * (deriv a.k x + deriv v x)
  have k := a.smooth.1.continuous
  have p : Continuous (deriv a.k) := fixed (ReadOne.profile a).slope
  have r := read_second_cont a
  have f₀ : Continuous v := fixed h.one.value
  have f₁ : Continuous (deriv v) := fixed h.one.slope
  have y : Continuous (Quarter.variation a.k v) := fixed (h.one.vary a)
  have z : Continuous (gNonlin a.k v) := fixed (h.one.nonlinear a)
  refine ⟨f,?_,?_⟩
  · unfold f localQuadratic
    fun_prop
  · intro x hx
    rw [bNonlin,(dq x hx).deriv]

end SliceTwo

#print axioms SliceTwo.dilate
#print axioms SliceTwo.lower
#print axioms SliceTwo.remainder

end LengthGrowth.RotatingFront.Rows.Join
