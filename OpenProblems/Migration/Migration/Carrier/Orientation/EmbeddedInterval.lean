import Migration.Carrier.Orientation.PhaseOrientation

/-! # Retaining turning number and an embedded interval in the smooth normal flow -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orientation

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open Junction ArcGauge NormalFlow
variable {a b c r s B ε : ℝ} {ν : ℂ} {U V : ℝ → ℝ → ℂ} {m : ℤ}

theorem hold_turns (d : Immersion a b U) (i : s∈Icc a b) (j : t∈Icc a b)
    (k : Turns (U s) m) : Turns (U t) m := by
  have r := i.1.trans i.2
  have v := NormalFlow.track d r
  rw [←hold_eq (X:=U) r i] at k
  rw [←hold_eq (X:=U) r j]
  exact homotopy v.speed v.per v.nonzero k t

theorem select_turns (d : Immersion a b U) (i : s∈Icc a b) (r : ℝ)
    (k : Turns (U s) m) : Turns (select (U s) r) m := by
  obtain ⟨_,φ,c,g,w⟩ := k
  have p : Continuous (parameter (U s) r) :=
    continuous_iff_continuousAt.mpr fun x => (parameter_d d i r x).continuousAt
  have v := transport_immersion d (continuous_const (y:=r))
  refine ⟨v.speed s i,φ ∘ parameter (U s) r,c.comp p,fun x => ?_,fun x => ?_⟩
  · have b := ((curve_d d i (parameter (U s) r x)).hasDerivAt.scomp x
      (parameter_d d i r x)).deriv
    change deriv (select (U s) r) x = _ at b
    rw [Function.comp_apply,g,b,Complex.real_smul,
      Complex.arg_real_mul _ (inv_pos.mpr (coord_pos d i _))]
  · have j : parameter (U s) r (x+2*π) = parameter (U s) r x+2*π := by
      rw [parameter,parameter,add_right_comm]
      exact point_shift d i _
    rw [Function.comp_apply,j,w,Function.comp_apply]

end

/-! ## Preserving embedded slices along a characteristic reparametrization -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open Junction ArcGauge NormalFlow
variable {a b c r s B ε : ℝ} {ν : ℂ} {U V : ℝ → ℝ → ℂ} {m : ℤ}
open Smoothing Evolution RestartDuhamel MaterialGauge
variable {κ δ T : ℝ} {σ : ℝ → ℝ}

theorem simple_comp {f : ℝ → ℝ} (k : Gap.Embedded X) (a : StrictMono f)
    (p : ∀ x, f (x+2*π) = f x + 2*π) :
    InjOn (X ∘ f) (Ico 0 (2*π)) := by
  have b : f (2*π)=f 0+2*π := by simpa only [zero_add] using p 0
  have w : MapsTo f (Ico 0 (2*π)) (Ico (f 0) (f 0+2*π)) :=
    fun _ i => ⟨a.monotone i.1,(a i.2).trans_eq b⟩
  exact (k.simple _).comp a.injective.injOn w

theorem pure (d : EqualFlow a b κ U) (l : a<s) (i : s<t) (j : t<b) :
    ∃ F, Gap.Evolution (normalSpeed κ) (t-s) F ∧ F 0=U s ∧
      Set.range (F (t-s))=Set.range (U t) ∧
      ∀ r∈Icc 0 (t-s), Gap.Embedded (U (s+r)) → Gap.Embedded (F r) := by
  obtain ⟨σ,k,p,e⟩ := choose_clock l i j
  obtain ⟨q,u,h,f,g,o⟩ := smooth_characteristics (along_clock d k p)
    (fun t => rate_cycle d (Ioo_subset_Icc_self (p t)))
  let Q := labels d k p h f g
  have v := sub_pos.mpr i
  have w : Gap.Evolution (normalSpeed κ) (t-s) Q.reparam.position := by
    refine ⟨v,?_,?_,?_,?_⟩
    · exact Q.reparam.joint_smooth.mono (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
    · exact fun t _ => Q.reparam.periodic _ (mem_univ t)
    · exact fun t _ => Q.reparam.immersion _ (mem_univ t)
    intro z i x
    exact (Flow.joint_smooth_time_hasDerivAt (f:=Q.reparam.position) isOpen_univ
      Q.reparam.joint_smooth (mem_univ z) x).congr_deriv (normal_path d k p Q e u i x)
  refine ⟨_,w,?_,?_,?_⟩
  · funext x
    change U (σ 0) (q 0 x) = U s x
    rw [u.start,e 0 (left_mem_Icc.mpr v.le),add_zero]
  · have b := (o (t-s)).range_comp (U (σ (t-s)))
    rw [e _ (right_mem_Icc.mpr v.le),add_sub_cancel] at b
    change Set.range (U (σ (t-s)) ∘ q (t-s))=_
    rw [e _ (right_mem_Icc.mpr v.le),add_sub_cancel]
    exact b
  intro r z m
  rw [← e r z] at m
  exact (Gap.embedded_iff (w.per _ z) ((Gap.trace w.smooth z).of_le
    (by decide))).mpr ⟨w.regular _ z,simple_comp (X:=U (σ r)) (f:=q r) m (strictMono_of_deriv_pos (f r)) (g r)⟩

end

/-! ## A quantitative embedded interval survives smoothing and both changes of gauge -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open Junction ArcGauge NormalFlow
variable {a b c r s B ε : ℝ} {ν : ℂ} {U V : ℝ → ℝ → ℂ} {m : ℤ}
open Smoothing Evolution RestartDuhamel MaterialGauge
variable {κ δ T : ℝ} {σ : ℝ → ℝ}

theorem interior (d : EqualFlow a b κ U) (l : a<s) (i : s<t) (j : t<b)
    (w : Gap.Window ν u B δ (U s) (U t)) (y : Turns (U s) m)
    (z : s < -r) (k : 0<t) (q : ∀ x∈Ico a 0, Gap.Embedded (U x)) :
    ∃ F, Gap.Evolution (normalSpeed κ) (t-s) F ∧ F 0=U s ∧
      Gap.Window ν u B δ (F 0) (F (t-s)) ∧
      (∀ x∈Icc 0 (t-s), Turns (F x) m) ∧ ∀ x∈Icc 0 r, Gap.Embedded (F x) := by
  obtain ⟨F,v,o,e,h⟩ := pure d l i j
  have p := right_mem_Icc.mpr (sub_pos.mpr i).le
  refine ⟨F,v,o,?_,fun _ a => preserve v.slab (left_mem_Icc.mpr v.pos.le)
    (by rwa [o]) a,?_⟩
  · rw [o]
    refine ⟨w.unit,w.init,(Gap.trace v.smooth p).continuous,w.low,?_⟩
    rw [bottom_image (v.per _ p) (d.closed _ ⟨(l.trans i).le,j.le⟩) e]
    exact w.high
  intro x a₀
  obtain ⟨x₀,x₁⟩ := a₀
  exact h x ⟨x₀,by linarith⟩ (q _ ⟨by linarith,by linarith⟩)

theorem measured (d : Passage ν B a c b U) (j : Turns (U a) m)
    (q : ∀ x∈Ico a 0, Gap.Embedded (U x)) (e : 0<ε) (r : ℝ)
    (y : a < -r) (k : 0<r) :
    ∃ T F l δ, r∈Ioo 0 T ∧ 0<δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
      Gap.Window ν l B δ (F 0) (F T) ∧ (∀ t∈Icc 0 T, Turns (F t) m) ∧
      (∀ x∈Icc 0 r, Gap.Embedded (F x)) ∧
      |Repeat.length (F 0)-Repeat.length (U a)| < ε ∧
      |Repeat.energy (F 0)-Repeat.energy (U a)| < ε ∧ |T-(b-a)| < 2*ε := by
  have z := d.pieces
  have o := z.after.trans z.later
  have δ₀ := z.before.trans o
  have i := left_mem_Icc.mpr δ₀.le
  have f := z.immersion
  obtain ⟨w,_,_,g⟩ := equal_across z
  obtain ⟨l,δ,p,h⟩ := d.margin
  have n := select_window f i (w a) (right_mem_Icc.mpr δ₀.le) (w b) h
  have E : 0 < min ε (min (-r-a) b) :=
    lt_min e (lt_min (sub_pos.mpr y) o)
  obtain ⟨s,t,v,u,h₁,h₂,h₃,W,L,H⟩ := inside_window g.toImmersion δ₀ n E
  have v₁ := (lt_min_iff.mp (lt_min_iff.mp h₂).2).1
  have v₂ := (lt_min_iff.mp (lt_min_iff.mp h₃).2).2
  have s₀ : s < -r := by linarith only [v₁]
  have t₀ : 0<t := by linarith only [v₂]
  have m₀ := hold_turns g.toImmersion i ⟨v.le,(u.trans h₁).le⟩ (select_turns f i (w a) j)
  have q₀ : ∀ x∈Ico a 0, Gap.Embedded (transport U w x) :=
    fun x a₁ => select_simple f ⟨a₁.1,a₁.2.le.trans o.le⟩ (w x) (q _ a₁)
  obtain ⟨F,D,J,P,A,Q⟩ := interior g v u h₁ W m₀ s₀ t₀ q₀
  rw [free_normal] at D
  refine ⟨t-s,F,l,δ,⟨k,by linarith only [s₀,t₀]⟩,p,D,P,A,Q,?_,?_,?_⟩
  · rw [J,←select_perimeter f i (w a)]
    exact (lt_min_iff.mp L).1
  · rw [J,←InitialEnergy.select_energy f i (w a)]
    exact (lt_min_iff.mp H).1
  · exact abs_lt.mpr ⟨by linarith only [(lt_min_iff.mp h₂).1,(lt_min_iff.mp h₃).1],
      by linarith only [v,h₁,e]⟩

end

end Orientation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orientation.hold_turns
#print axioms MigrationGeometry.Carrier.Orientation.select_turns
#print axioms MigrationGeometry.Carrier.Orientation.simple_comp
#print axioms MigrationGeometry.Carrier.Orientation.pure
#print axioms MigrationGeometry.Carrier.Orientation.interior
#print axioms MigrationGeometry.Carrier.Orientation.measured
