import LemniscateSpectrum.Integral
import LemniscateSpectrum.Asymptotic

/-! A bounded inverse whenever the homogeneous problem has trivial kernel. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Periodic
namespace Cell
variable {P L : ℝ} (C : Cell P) (w : ℂ)

/-- Correct the endpoint discrepancy of one particular solution. -/
def correction (H : Space L) :=
  Ring.inverse (C.terminal w L) (-C.particular w H L)

def answer (H : Space L) : Trace :=
  C.particular w H + (C.ivp w 0 (C.correction w H)).data

theorem correction_cont : Continuous (C.correction (L:=L) w) := by
  have e : Continuous (fun H : Space L => C.particular w H L) :=
    (C.particular_cont (L:=L) w).comp (f:=fun H => (H,L)) (continuous_id.prodMk continuous_const)
  exact (Ring.inverse (C.terminal w L)).continuous.comp e.neg

theorem answer_cont : Continuous (Function.uncurry (C.answer (L:=L) w)) := by
  have e : Continuous (fun p : Data × ℝ => (C.ivp w 0 p.1).data p.2) :=
    C.path_cont (F:=fun _ => 0) (continuous_const (y:=w)) continuous_zero continuous_id
  have d : Continuous (fun p : Space L × ℝ => (C.correction w p.1,p.2)) :=
    ((C.correction_cont w).comp continuous_fst).prodMk continuous_snd
  exact (C.particular_cont w).add (e.comp d)

theorem answer_fixed (H : Space L) : Continuous (C.answer w H) :=
  (C.answer_cont (L:=L) w).comp (f:=fun t => (H,t)) (continuous_const.prodMk continuous_id)

variable {w} {n : ℕ}

theorem answer_ok (r : ¬ C.PeriodicMode n w) (H : Space (n*P)) : C.Weak w H (C.answer w H) := by
  constructor
  · have p := (C.particular_ok w H).add (C.extend w (C.correction w H)).interior
    rw [add_zero] at p
    exact p
  · have p := C.terminal_reach r (- C.particular w H (n*P))
    rw [terminal_apply] at p
    change (C.ivp w 0 (C.correction w H)).data (n*P) - C.correction w H = _ at p
    rw [answer,Pi.add_apply,Pi.add_apply,C.particular_zero,zero_add,
      C.ivp_zero _ _ continuous_zero,sub_eq_iff_eq_add.mp p]
    abel

end Cell

end

section

namespace Periodic
variable {L : ℝ}

theorem mem {g : ℝ → ℂ} (c : Continuous g) (L : ℝ) : MemLp g 2 (measure L) := by
  obtain ⟨K,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (c.continuousOn (s:=Icc 0 L))
  exact MemLp.of_bound c.aestronglyMeasurable K
    (ae_restrict_of_forall_mem measurableSet_Icc h)

def read (L : ℝ) {g : ℝ → ℂ} (c : Continuous g) : Space L := (mem c L).toLp g

theorem read_ae {g : ℝ → ℂ} (c : Continuous g) : ⇑(read L c) =ᵐ[measure L] g :=
  (mem c L).coeFn_toLp

theorem ae_zero {g : ℝ → ℂ} (c : Continuous g) (p : 0 < L)
    (z : g =ᵐ[measure L] 0) : ∀ x ∈ Icc (0:ℝ) L, g x = 0 := by
  by_contra! v
  obtain ⟨x,h,k⟩ := v
  have m := mass_pos p c ⟨x,h,k⟩
  have a : mass L g = ∫ _ in (0:ℝ)..L, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le p.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp z] with y hy
    intro u
    simp only [hy (Ioc_subset_Icc_self u),Pi.zero_apply,map_zero]
  rw [intervalIntegral.integral_zero] at a
  exact m.ne' a

theorem output_cont {D : Type} [TopologicalSpace D] {f : D → Space L}
    {g : D → ℝ → ℂ} (c : Continuous (Function.uncurry g))
    (rep : ∀ p, ⇑(f p) =ᵐ[measure L] g p) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have e : Continuous (fun p : D × ℝ => ‖g p.1 p.2 - g q p.2‖) :=
    (c.sub (c.comp (f:=fun p : D × ℝ => (q,p.2)) (continuous_const.prodMk continuous_snd))).norm
  have k : 0 ≤ envelope L := by unfold envelope; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (envelope L+1)
  have a : 0 < δ := by unfold δ; positivity
  have b : envelope L * δ < ε := by
    unfold δ
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have u : ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc 0 L, ‖g p t - g q t‖ < δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
      (P:=fun p t => ‖g p t - g q t‖ < δ)
    intro t _
    exact (e.continuousAt (x:=(q,t))).eventually_lt continuousAt_const
      (by simpa only [sub_self,norm_zero] using a)
  filter_upwards [u] with p hp
  rw [dist_eq_norm_sub]
  apply lt_of_le_of_lt _ b
  apply Lp.norm_le_of_ae_bound a.le
  filter_upwards [Lp.coeFn_sub (f p) (f q),rep p,rep q,
    ae_restrict_mem (μ:=volume) (s:=Icc 0 L) measurableSet_Icc] with t ht v w y
  rw [ht,Pi.sub_apply,v,w]
  exact (hp _ y).le

end Periodic

end

section

open Periodic
namespace Cell
variable {P L : ℝ} (C : Cell P) (w : ℂ)

/-- Trace form of (A-w)f=H on a periodic interval. -/
def Resolves (H f : Space L) : Prop :=
  ∃ U, C.Weak w H U ∧ ⇑f =ᵐ[Periodic.measure L] (fun x => (U x).1)

def image (H : Space L) : Space L :=
  Periodic.read L (C.answer_fixed w H).fst

theorem image_ae (H : Space L) :
    ⇑(C.image w H) =ᵐ[Periodic.measure L] (fun x => (C.answer w H x).1) :=
  read_ae (C.answer_fixed w H).fst

theorem image_cont : Continuous (C.image (L:=L) w) :=
  output_cont (g:=fun H x => (C.answer w H x).1) (C.answer_cont w).fst (C.image_ae w)

variable {w} {n : ℕ} (r : ¬ C.PeriodicMode n w)

include r in
theorem solves_iff (H f : Space (n*P)) : C.Resolves w H f ↔ f = C.image w H := by
  constructor
  · rintro ⟨U,b,q⟩
    have e := b.unique (C.answer_ok r H) r
    apply Lp.ext
    refine q.trans (EventuallyEq.trans ?_ (C.image_ae w H).symm)
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun x h => congrArg Prod.fst (e h))
  · rintro rfl
    exact ⟨_,C.answer_ok r H,C.image_ae w H⟩

/-- An actual bounded complex linear map. Its value is independent of
all choices of representatives of L² functions. -/
def inverse : Space (n*P) →L[ℂ] Space (n*P) :=
  { toFun := C.image w
    cont := C.image_cont w
    map_add' := by
      intro f g
      symm
      apply (C.solves_iff r _ _).mp
      refine ⟨_,(C.answer_ok r f).add (C.answer_ok r g),?_⟩
      filter_upwards [Lp.coeFn_add (C.image w f) (C.image w g),C.image_ae w f,
        C.image_ae w g] with x a b c
      rw [a,Pi.add_apply,b,c]
      rfl
    map_smul' := by
      intro a f
      rw [RingHom.id_apply]
      symm
      apply (C.solves_iff r _ _).mp
      refine ⟨_,(C.answer_ok r f).smul a,?_⟩
      filter_upwards [Lp.coeFn_smul a (C.image w f),C.image_ae w f] with x b c
      rw [b,Pi.smul_apply,c]
      rfl }

theorem inverse_spec (H f : Space (n*P)) :
    C.Resolves w H f ↔ f = C.inverse r H := C.solves_iff r H f

end Cell

end

section

namespace Periodic
variable {L : ℝ}

theorem extend_on {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (p : 0 ≤ L) (c : ContinuousOn f (Icc 0 L)) : ∃ g, Continuous g ∧ EqOn g f (Icc 0 L) := by
  let g (x : ℝ) := f (projIcc 0 L p x)
  refine ⟨g,c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun x => (projIcc 0 L p x).property),?_⟩
  intro t ht
  unfold g
  rw [projIcc_of_mem _ ht]

theorem primitive_on {H : Space L} {g : ℝ → ℂ} (h : ⇑H =ᵐ[measure L] g) :
    EqOn (primitive H) (fun t => ∫ x in (0:ℝ)..t, g x) (Icc 0 L) := by
  intro t ht
  change primitive H t = ∫ x in (0:ℝ)..t, g x
  rw [primitive_eq,intervalIntegral.integral_of_le ht.1]
  have b : Ioc 0 t ⊆ Icc 0 L := fun x hx => ⟨hx.1.le,hx.2.trans ht.2⟩
  have k : (measure L).restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) :=
    Measure.restrict_restrict_of_subset b
  change ∫ x, H x ∂(measure L).restrict (Ioc 0 t) = _
  have a : ⇑H =ᵐ[(measure L).restrict (Ioc 0 t)] g := ae_restrict_of_ae h
  rw [integral_congr_ae a,k]

theorem primitive_derivative {H : Space L} {g : ℝ → ℂ} (c : ContinuousOn g (Icc 0 L))
    (h : ⇑H =ᵐ[measure L] g) (t : ℝ) (ht : t ∈ Icc (0:ℝ) L) :
    HasDerivWithinAt (primitive H) (g t) (Icc 0 L) t := by
  obtain ⟨u,cu,e⟩ := extend_on (ht.1.trans ht.2) c
  have m := primitive_on (H:=H) (g:=u)
    (h.trans (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => (e hx).symm))
  have d := intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable 0 t)
    (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt
  rw [←e ht]
  exact d.hasDerivWithinAt.congr (fun _ hx => m hx) (m ht)

end Periodic

namespace Cell
variable {L : ℝ}

theorem force_deriv {t : ℝ} {f : ℝ → ℂ} {a : ℂ}
    (d : HasDerivWithinAt f a (Icc 0 L) t) : HasDerivWithinAt (fun x => force (f x))
      (force a) (Icc 0 L) t := by
  have z : HasDerivWithinAt (fun _ => (0:ℂ)) 0 (Icc 0 L) t :=
    (hasDerivAt_const _ _).hasDerivWithinAt
  exact z.prodMk (z.prodMk (z.prodMk (d.neg.div_const 4)))

end Cell

end

section

open Periodic
namespace Cell
variable {P L : ℝ} {C : Cell P} {w : ℂ} {H f : Space L} {U : Trace}

theorem system_shift (C : Cell P) (w b : ℂ) (x : ℝ) (v : Data) :
    C.system (w-b) x v = C.system w x v - force (b*v.1) := by
  change (v.2.1,v.2.2.1,v.2.2.2,C.tail (w-b) x v) =
    (v.2.1,v.2.2.1,v.2.2.2,C.tail w x v) - force (b*v.1)
  simp only [force,Prod.mk_sub_mk,sub_zero,tail,Prod.mk.injEq]
  exact ⟨trivial,trivial,trivial,by ring⟩

theorem Weak.shift (p : C.Weak w H U) (b : ℂ)
    (h : ⇑f =ᵐ[Periodic.measure L] (fun x => (U x).1)) :
    C.Weak (w-b) (H+b • f) U := by
  refine ⟨⟨p.cont,fun t ht => ?_⟩,p.seam⟩
  have m := force_deriv ((primitive_derivative p.cont.fst h t ht).const_mul b)
  have e := (p.ode t ht).sub m
  rw [system_shift]
  apply e.congr
  · intro y _
    simp only [Pi.sub_apply,primitive_add,primitive_smul,forcing_add,sub_add_eq_sub_sub]
  · simp only [Pi.sub_apply,primitive_add,primitive_smul,forcing_add,sub_add_eq_sub_sub]

/-- Graph of the unshifted periodic operator on L². -/
def Operator (C : Cell P) (f g : Space L) : Prop := C.Resolves 0 g f

theorem operator_iff :
    C.Operator f (H+w • f) ↔ C.Resolves w H f := by
  constructor
  · rintro ⟨V,p,h⟩
    have b := p.shift (-w) h
    rw [zero_sub,neg_neg,neg_smul,add_neg_cancel_right] at b
    exact ⟨_,b,h⟩
  · rintro ⟨V,p,h⟩
    have b := p.shift w h
    rw [sub_self] at b
    exact ⟨_,b,h⟩

/-- Spectrum defined by failure of the bounded inverse property
for the fixed graph. Either sign convention gives the same set. -/
def spectrum (C : Cell P) (L : ℝ) : Set ℂ :=
  {w | ¬ ∃ G : Space L →L[ℂ] Space L, ∀ H f, C.Operator f (H + w • f) ↔ f = G H}

theorem outside {n : ℕ} (r : ¬ C.PeriodicMode n w) : w ∉ C.spectrum (n*P) := by
  exact fun p => p ⟨C.inverse r,fun H f => operator_iff.trans (C.inverse_spec r H f)⟩

end Cell

end

section

open Periodic
namespace Cell
variable {P L : ℝ} {C : Cell P} {n : ℕ} {w : ℂ} {X : Jet}

def Eigen (C : Cell P) (w : ℂ) (f : Space L) := f ≠ 0 ∧ C.Operator f (w • f)

theorem eigen_iff {f : Space L} : C.Eigen w f ↔ f ≠ 0 ∧ C.Resolves w 0 f := by
  rw [Eigen,←operator_iff,zero_add]

theorem Eigen.classical {f : Space (n*P)} (e : C.Eigen w f) :
    ∃ X, C.Full w X ∧ Function.Periodic X.f (n*P) ∧ (∃ t, X.f t ≠ 0) ∧
      ⇑f =ᵐ[Periodic.measure (n*P)] X.f := by
  obtain ⟨k,U,p,h⟩ := eigen_iff.mp e
  obtain ⟨Y,b,t,g⟩ := p.homogeneous
  have a : ⇑f =ᵐ[Periodic.measure (n*P)] Y.f := h.trans
    (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => congrArg Prod.fst (g hx)))
  refine ⟨_,b,t,?_,a⟩
  by_contra! v
  apply k
  have z : Y.f =ᵐ[Periodic.measure (n*P)] 0 := Eventually.of_forall v
  exact Lp.ext (a.trans (z.trans (Lp.coeFn_zero _ _ _).symm))

theorem Full.eigen (b : C.Full w X) (p : Function.Periodic X.f (n*P))
    (h : 0 < n) (u : ∃ t, X.f t ≠ 0) : C.Eigen w (Periodic.read (n*P) b.smooth.cf) := by
  apply eigen_iff.mpr
  refine ⟨?_,_,b.traces p,read_ae _⟩
  intro k
  have a := read_ae (L:=n*P) b.smooth.cf
  rw [k] at a
  have d : 0 < n*P := mul_pos (by positivity) C.pos
  have e := Periodic.ae_zero b.smooth.cf d (a.symm.trans (Lp.coeFn_zero _ _ _))
  obtain ⟨x,t,v⟩ := b.local_nonzero u
  have l : P ≤ n*P := le_mul_of_one_le_left C.pos.le (by exact_mod_cast h)
  exact v (e _ ⟨t.1,t.2.trans l⟩)

theorem Eigen.in_spectrum {f : Space L} (e : C.Eigen w f) : w ∈ C.spectrum L := by
  rintro ⟨G,h⟩
  have a := (h 0 f).mp (by rw [zero_add]; exact e.2)
  rw [map_zero] at a
  exact e.1 a

theorem spectrum_iff (C : Cell P) (h : 0 < n) (w : ℂ) :
    w ∈ C.spectrum (n*P) ↔ C.PeriodicMode n w := by
  refine ⟨fun e => Classical.byContradiction fun k => outside k e,?_⟩
  rintro ⟨Y,b,p,u⟩
  exact (b.eigen p h u).in_spectrum

theorem spectrum_point (C : Cell P) (h : 0 < n) (w : ℂ) :
    w ∈ C.spectrum (n*P) ↔ ∃ f : Space (n*P), C.Eigen w f := by
  refine ⟨?_,fun ⟨_,v⟩ => v.in_spectrum⟩
  intro e
  obtain ⟨Y,b,p,u⟩ := (C.spectrum_iff h w).mp e
  exact ⟨_,b.eigen p h u⟩

end Cell

end

end LemniscateSpectrum
